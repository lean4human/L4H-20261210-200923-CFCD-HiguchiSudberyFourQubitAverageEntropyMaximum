import D5.S3.Quantum.Entanglement.HiguchiSudbery.PrimeReflection
import Batteries.Tactic.OpenPrivate

/-! Kernel-light polynomial operations for the Higuchi–Sudbery certificate identity.

Polynomials are the prime-encoded lists `List (ℕ × ℤ)` of trureturing `SparseReflection`, evaluated with its
`prime_eval`. `bmulTo` multiplies two polynomials and keeps only the products whose key lies in a band
`[lo, hi)` (`hi = 0` means no upper bound). `msort` sorts by key and adds equal keys, `mmerge` merges two
sorted lists the same way, and `dlit` unpacks 64-bit words (key, then 24 bits of signed coefficient).
All of them are written with `List.rec` and `Nat.rec`, so the kernel reduces them without `brecOn`. -/

open D5.S3.Quantum.Entanglement.HiguchiSudbery
open private prime_evalKey prime_evalTerm prime_eval
  from D5.S3.Quantum.Entanglement.HiguchiSudbery.SparseReflection
open private prime_evalKey_mul
  from D5.S3.Quantum.Entanglement.HiguchiSudbery.PrimeReflection

namespace HS4Cert

abbrev Poly : Type := List (ℕ × ℤ)
abbrev Item : Type := ℤ × Poly × Poly

def inB (lo hi k : ℕ) : Bool := Nat.ble lo k && (Nat.beq hi 0 || Nat.blt k hi)

def brow (lo hi : ℕ) (w : ℤ) (t : ℕ × ℤ) (q r : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) r
    (fun u _ s => bif inB lo hi (t.1 * u.1) then (t.1 * u.1, w * (t.2 * u.2)) :: s else s) q

def bmulTo (lo hi : ℕ) (w : ℤ) (p q r : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) r (fun t _ s => brow lo hi w t q s) p

def bcat (lo hi : ℕ) (g : List Item) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun it _ r => bmulTo lo hi it.1 it.2.1 it.2.2 r) g

def izero (c : ℤ) : Bool := Int.casesOn (motive := fun _ => Bool) c (fun n => Nat.beq n 0) (fun _ => false)

def mmerge (p : Poly) : Poly → Poly :=
  List.rec (motive := fun _ => Poly → Poly) (fun q => q)
    (fun a as ih q => List.rec (motive := fun _ => Poly) (a :: as)
      (fun b bs go => bif Nat.blt a.1 b.1 then a :: ih (b :: bs)
        else bif Nat.blt b.1 a.1 then b :: go
        else bif izero (a.2 + b.2) then ih bs else (a.1, a.2 + b.2) :: ih bs) q) p

def msplit (l : Poly) : Poly × Poly :=
  List.rec (motive := fun _ => Poly × Poly) ([], []) (fun a _ r => (a :: r.2, r.1)) l

def msort (n : ℕ) : Poly → Poly :=
  Nat.rec (motive := fun _ => Poly → Poly) (fun l => l)
    (fun _ ih l => List.casesOn (motive := fun _ => Poly) l []
      (fun a l' => List.casesOn (motive := fun _ => Poly) l' (bif izero a.2 then [] else [a])
        (fun _ _ => mmerge (ih (msplit l).1) (ih (msplit l).2)))) n

def piece (lo hi : ℕ) (g : List Item) : Poly := msort 24 (bcat lo hi g)

def dword (w : ℕ) : ℕ × ℤ :=
  (w / 16777216, bif Nat.beq (w % 2) 0 then Int.ofNat (w % 16777216 / 2) else Int.negSucc (w % 16777216 / 2))

def dlit (n : ℕ) : ℕ → Poly :=
  Nat.rec (motive := fun _ => ℕ → Poly) (fun _ => [])
    (fun _ ih v => dword (v % 18446744073709551616) :: ih (v / 18446744073709551616)) n

/-- `ChainOK lo hi L acc m`: starting from the running sum `acc` at position `m` of `L`, each step merges
the band part of the next `n` items into the running sum, and the sum is empty when `L` is used up. -/
inductive ChainOK (lo hi : ℕ) (L : List Item) : Poly → ℕ → Prop
  | nil {m : ℕ} : L.length = m → ChainOK lo hi L [] m
  | cons {acc a : Poly} {m : ℕ} (n : ℕ) :
      mmerge acc (piece lo hi ((L.drop m).take n)) = a → ChainOK lo hi L a (m + n) → ChainOK lo hi L acc m

section Eval
variable {R : Type*} [CommRing R] (x : ℕ → R)

theorem ev_nil : prime_eval x [] = 0 := by simp [prime_eval]
theorem ev_cons (t : ℕ × ℤ) (p : Poly) :
    prime_eval x (t :: p) = (t.2 : R) * prime_evalKey x t.1 + prime_eval x p := by
  simp [prime_eval, prime_evalTerm]
theorem ev_append (p q : Poly) : prime_eval x (p ++ q) = prime_eval x p + prime_eval x q := by
  simp [prime_eval]

theorem inB_zero_zero (k : ℕ) : inB 0 0 k = true := by simp [inB]

theorem ev_brow (lo hi : ℕ) (w : ℤ) (t : ℕ × ℤ) (q r : Poly) :
    prime_eval x (brow lo hi w t q r) = prime_eval x (brow lo hi w t q []) + prime_eval x r := by
  induction q with
  | nil => simp [brow, ev_nil]
  | cons u q ih =>
    show prime_eval x (bif inB lo hi (t.1 * u.1) then (t.1 * u.1, w * (t.2 * u.2)) :: brow lo hi w t q r
        else brow lo hi w t q r) = prime_eval x (bif inB lo hi (t.1 * u.1) then
        (t.1 * u.1, w * (t.2 * u.2)) :: brow lo hi w t q [] else brow lo hi w t q []) + prime_eval x r
    cases inB lo hi (t.1 * u.1)
    · simpa using ih
    · simp only [Bool.cond_true, ev_cons, ih]; ring

theorem ev_bmulTo (lo hi : ℕ) (w : ℤ) (p q r : Poly) :
    prime_eval x (bmulTo lo hi w p q r) = prime_eval x (bmulTo lo hi w p q []) + prime_eval x r := by
  induction p with
  | nil => simp [bmulTo, ev_nil]
  | cons t p ih =>
    show prime_eval x (brow lo hi w t q (bmulTo lo hi w p q r)) =
      prime_eval x (brow lo hi w t q (bmulTo lo hi w p q [])) + prime_eval x r
    rw [ev_brow, ev_brow x lo hi w t q (bmulTo lo hi w p q []), ih]; ring

theorem inB_top (lo k : ℕ) : inB lo 0 k = decide (lo ≤ k) := by
  rw [Bool.eq_iff_iff]; simp [inB, Nat.ble_eq]

theorem inB_mid (lo c k : ℕ) (hc : c ≠ 0) : inB lo c k = decide (lo ≤ k ∧ k < c) := by
  rw [Bool.eq_iff_iff]; simp [inB, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, hc]
theorem ev_brow_split {lo c : ℕ} (hlc : lo ≤ c) (hc : 0 < c) (w : ℤ) (t : ℕ × ℤ) (q : Poly) :
    prime_eval x (brow lo 0 w t q []) =
      prime_eval x (brow lo c w t q []) + prime_eval x (brow c 0 w t q []) := by
  induction q with
  | nil => simp [brow, ev_nil]
  | cons u q ih =>
    show prime_eval x (bif inB lo 0 (t.1 * u.1) then (t.1 * u.1, w * (t.2 * u.2)) :: brow lo 0 w t q []
        else brow lo 0 w t q []) =
      prime_eval x (bif inB lo c (t.1 * u.1) then (t.1 * u.1, w * (t.2 * u.2)) :: brow lo c w t q []
        else brow lo c w t q []) +
      prime_eval x (bif inB c 0 (t.1 * u.1) then (t.1 * u.1, w * (t.2 * u.2)) :: brow c 0 w t q []
        else brow c 0 w t q [])
    rw [inB_top, inB_mid lo c _ (Nat.pos_iff_ne_zero.mp hc), inB_top]
    by_cases hl : lo ≤ t.1 * u.1
    · by_cases hk : t.1 * u.1 < c
      · have hk' : ¬ c ≤ t.1 * u.1 := by omega
        simp only [hl, hk, hk', and_self, decide_true, decide_false, Bool.cond_true, Bool.cond_false,
          ev_cons, ih]
        ring
      · have hk' : c ≤ t.1 * u.1 := by omega
        simp only [hl, hk, hk', and_false, decide_true, decide_false, Bool.cond_true, Bool.cond_false,
          ev_cons, ih]
        ring
    · have hk' : ¬ c ≤ t.1 * u.1 := by omega
      simp only [hl, hk', false_and, decide_false, Bool.cond_false, ih]
theorem ev_bmulTo_split {lo c : ℕ} (hlc : lo ≤ c) (hc : 0 < c) (w : ℤ) (p q : Poly) :
    prime_eval x (bmulTo lo 0 w p q []) =
      prime_eval x (bmulTo lo c w p q []) + prime_eval x (bmulTo c 0 w p q []) := by
  induction p with
  | nil => simp [bmulTo, ev_nil]
  | cons t p ih =>
    show prime_eval x (brow lo 0 w t q (bmulTo lo 0 w p q [])) =
      prime_eval x (brow lo c w t q (bmulTo lo c w p q [])) +
        prime_eval x (brow c 0 w t q (bmulTo c 0 w p q []))
    rw [ev_brow, ev_brow x lo c, ev_brow x c 0, ih, ev_brow_split x hlc hc]; ring

theorem ev_brow_full (w : ℤ) (t : ℕ × ℤ) (q : Poly) :
    prime_eval x (brow 0 0 w t q []) = (w : R) * ((t.2 : R) * prime_evalKey x t.1) * prime_eval x q := by
  induction q with
  | nil => simp [brow, ev_nil]
  | cons u q ih =>
    show prime_eval x (bif inB 0 0 (t.1 * u.1) then (t.1 * u.1, w * (t.2 * u.2)) :: brow 0 0 w t q []
        else brow 0 0 w t q []) = _
    rw [inB_zero_zero, Bool.cond_true, ev_cons, ih, ev_cons, prime_evalKey_mul]; push_cast; ring

theorem ev_bmulTo_full (w : ℤ) (p q : Poly) :
    prime_eval x (bmulTo 0 0 w p q []) = (w : R) * prime_eval x p * prime_eval x q := by
  induction p with
  | nil => simp [bmulTo, ev_nil]
  | cons t p ih =>
    show prime_eval x (brow 0 0 w t q (bmulTo 0 0 w p q [])) = _
    rw [ev_brow, ih, ev_brow_full, ev_cons]; ring

/-- Sum over items of the band part of `w * a * b`. -/
noncomputable def bandTotal (lo hi : ℕ) (IT : List Item) : R :=
  (IT.map (fun it => prime_eval x (bmulTo lo hi it.1 it.2.1 it.2.2 []))).sum

theorem bandTotal_split {lo c : ℕ} (hlc : lo ≤ c) (hc : 0 < c) (IT : List Item) :
    bandTotal x lo 0 IT = bandTotal x lo c IT + bandTotal x c 0 IT := by
  induction IT with
  | nil => simp [bandTotal]
  | cons it IT ih =>
    simp only [bandTotal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ev_bmulTo_split x hlc hc]; ring

/-- The value `w * a * b` of an item `(w, a, b)`. -/
noncomputable def itemVal (it : Item) : R := (it.1 : R) * prime_eval x it.2.1 * prime_eval x it.2.2

theorem bandTotal_full (IT : List Item) : bandTotal x 0 0 IT = (IT.map (itemVal x)).sum := by
  induction IT with
  | nil => simp [bandTotal]
  | cons it IT ih =>
    simp only [bandTotal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ev_bmulTo_full]
    rfl

theorem ev_bcat (lo hi : ℕ) (g : List Item) : prime_eval x (bcat lo hi g) = bandTotal x lo hi g := by
  induction g with
  | nil => simp [bcat, bandTotal, ev_nil]
  | cons it g ih =>
    show prime_eval x (bmulTo lo hi it.1 it.2.1 it.2.2 (bcat lo hi g)) = _
    rw [ev_bmulTo, ih]; simp [bandTotal]

theorem izero_eq {c : ℤ} (h : izero c = true) : c = 0 := by
  cases c with
  | ofNat n => simp only [izero, Nat.beq_eq] at h; simp [h]
  | negSucc n => simp [izero] at h

theorem ev_mmerge (p q : Poly) : prime_eval x (mmerge p q) = prime_eval x p + prime_eval x q := by
  induction p generalizing q with
  | nil => show prime_eval x q = prime_eval x [] + prime_eval x q; rw [ev_nil, zero_add]
  | cons a as ihp =>
    induction q with
    | nil => show prime_eval x (a :: as) = prime_eval x (a :: as) + prime_eval x []; rw [ev_nil, add_zero]
    | cons b bs ihq =>
      show prime_eval x (bif Nat.blt a.1 b.1 then a :: mmerge as (b :: bs)
        else bif Nat.blt b.1 a.1 then b :: mmerge (a :: as) bs
        else bif izero (a.2 + b.2) then mmerge as bs else (a.1, a.2 + b.2) :: mmerge as bs) = _
      cases h1 : Nat.blt a.1 b.1
      · cases h2 : Nat.blt b.1 a.1
        · have hk : a.1 = b.1 := by simp only [Bool.eq_false_iff, ne_eq, Nat.blt_eq] at h1 h2; omega
          cases h3 : izero (a.2 + b.2)
          · simp only [Bool.cond_false, ev_cons, ihp, hk]; push_cast; ring
          · have hz' : (a.2 : R) + (b.2 : R) = 0 := by
              have := congrArg (fun c : ℤ => (c : R)) (izero_eq h3); push_cast at this; exact this
            simp only [Bool.cond_false, Bool.cond_true, ev_cons, ihp, hk]
            linear_combination -(prime_evalKey x b.1) * hz'
        · simp only [Bool.cond_false, Bool.cond_true, ev_cons, ihq]; ring
      · simp only [Bool.cond_true, ev_cons, ihp]; ring
theorem ev_msplit (l : Poly) : prime_eval x (msplit l).1 + prime_eval x (msplit l).2 = prime_eval x l := by
  induction l with
  | nil => simp [msplit, ev_nil]
  | cons a l ih =>
    show prime_eval x (a :: (msplit l).2) + prime_eval x (msplit l).1 = _
    rw [ev_cons, ev_cons, ← ih]; ring

theorem ev_msort (n : ℕ) (l : Poly) : prime_eval x (msort n l) = prime_eval x l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · show prime_eval x (bif izero a.2 then [] else [a]) = _
      cases h : izero a.2
      · rfl
      · simp [ev_cons, ev_nil, izero_eq h]
    · show prime_eval x (mmerge (msort n (msplit (a :: b :: l)).1) (msort n (msplit (a :: b :: l)).2)) = _
      rw [ev_mmerge, ih, ih, ev_msplit]

theorem ev_piece (lo hi : ℕ) (g : List Item) : prime_eval x (piece lo hi g) = bandTotal x lo hi g := by
  rw [piece, ev_msort, ev_bcat]

theorem bandTotal_append (lo hi : ℕ) (g h : List Item) :
    bandTotal x lo hi (g ++ h) = bandTotal x lo hi g + bandTotal x lo hi h := by
  simp [bandTotal]

theorem chain_sound {lo hi : ℕ} {L : List Item} {acc : Poly} {m : ℕ} (h : ChainOK lo hi L acc m) :
    prime_eval x acc + bandTotal x lo hi (L.drop m) = 0 := by
  induction h with
  | nil hl =>
    rw [List.drop_eq_nil_of_le (by omega), ev_nil]
    simp [bandTotal]
  | @cons acc a m n e _ ih =>
    rw [← e, ev_mmerge, ev_piece] at ih
    have hdd : (L.drop m).drop n = L.drop (m + n) := by simp [List.drop_drop]
    rw [← List.take_append_drop n (L.drop m), bandTotal_append, hdd]
    linear_combination ih

theorem band_zero {lo hi : ℕ} {L : List Item} (h : ChainOK lo hi L [] 0) : bandTotal x lo hi L = 0 := by
  have := chain_sound x h
  rw [ev_nil, zero_add, List.drop_zero] at this
  exact this

end Eval

end HS4Cert
