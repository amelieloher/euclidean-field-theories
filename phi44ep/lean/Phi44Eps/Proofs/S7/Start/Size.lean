module

public import Phi44Eps.Proofs.S7.Start.BondFlow
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.OneSpin.Cumulants
import Phi44Eps.Proofs.S7.Start.Gronwall
import Mathlib.Tactic.Ring

/-!
# The size of the cumulants for a small coupling

Paper `paper/phi44eps.tex`, lines 1959–1966: (e.flow.smallg), `|V_n| ≤ C g^{n-1}` in the weighted norm, for all `t` and in every finite set, by induction on `n`. The constants depend on `n`, on the bounds of the mass, of the bonds
and of the two-point function only.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

/-- The data of the interpolation in a finite set, with the bounds on which the constants depend: the mass is in `[a,A]`, and the bonds and the two-point functions are bounded by `K` and `C₁` in the weighted norm. -/
structure Bonds (a A K C₁ : ℝ) {X : Type} [Fintype X] [DecidableEq X] (d : X → X → ℝ) (c : ℝ) (J : X → X → ℝ) (m g : ℝ) : Prop where
  dist : IsDist d
  rate : 0 ≤ c
  bond_nonneg : ∀ x y, 0 ≤ J x y
  bond_symm : ∀ x y, J x y = J y x
  bond : KerBound d c J K
  mass : m ∈ Set.Icc a A
  coupling : g ∈ Set.Ioc (0 : ℝ) 1
  pair : ∀ t ∈ Set.Icc (0 : ℝ) 1, KerBound d c (pairMoment (bondLaw g J m t)) C₁

section Lemmas

variable {X ι κ : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : X → X → ℝ} {c C : ℝ}

/-- A function that vanishes unless all points coincide. -/
theorem pinBound_of_const (hd : IsDist d) {F : (ι → X) → ℝ} (h0 : ∀ x i j, x i ≠ x j → F x = 0) (h1 : ∀ z, |F fun _ => z| ≤ C) : PinBound d c F C := by
  intro i o
  have : Nonempty ι := ⟨i⟩
  rw [sum_eq_single fun _ => o]
  · have h2 : diam d (fun _ : ι => o) = 0 := le_antisymm (diam_le fun _ _ => (hd.self o).le) (diam_nonneg hd _)
    simpa [h2] using h1 o
  · intro x _ hx
    split_ifs with hi
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      rw [h0 x i j (by rw [hi]; exact Ne.symm hj)]
      simp
    · rfl
  · simp

theorem PinBound.reindex {F : (ι → X) → ℝ} (h : PinBound d c F C) (e : κ ≃ ι) : PinBound d c (fun y : κ → X => F (y ∘ e.symm)) C := by
  intro k o
  refine le_trans (le_of_eq ?_) (h (e k) o)
  rw [← (e.symm.arrowCongr (Equiv.refl X)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  have h1 : (e.symm.arrowCongr (Equiv.refl X)) x = x ∘ e := by funext k; simp
  have h2 : diam d (x ∘ e) = diam d x := (e.prodCongr e).iSup_comp (g := fun p : ι × ι => d (x p.1) (x p.2))
  have h3 : (x ∘ e) ∘ e.symm = x := by funext i; simp
  rw [h1, h2]
  simp only [h3]
  rfl

theorem pinBound_pair (hd : IsDist d) (hc : 0 ≤ c) {M : X → X → ℝ} (h : KerBound d c M C) : PinBound d c (fun x : Fin 2 → X => M (x 0) (x 1)) C := by
  have h1 (x : Fin 2 → X) : Real.exp (c * diam d x) ≤ Real.exp (c * d (x 0) (x 1)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (diam_le fun i j => ?_) hc)
    have h0 := hd.nonneg (x 0) (x 1)
    fin_cases i <;> fin_cases j
    · exact (hd.self _).le.trans h0
    · exact le_rfl
    · exact (hd.symm _ _).le
    · exact (hd.self _).le.trans h0
  intro i o
  calc _ ≤ ∑ x : Fin 2 → X, (if x i = o then |M (x 0) (x 1)| * Real.exp (c * d (x 0) (x 1)) else 0) := by
        refine sum_le_sum fun x _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg _)
        · exact le_rfl
    _ = ∑ p : X × X, (if (![p.1, p.2] : Fin 2 → X) i = o then |M p.1 p.2| * Real.exp (c * d p.1 p.2) else 0) := by
        rw [← (finTwoArrowEquiv X).symm.sum_comp]
        rfl
    _ ≤ C := by
        rw [Fintype.sum_prod_type]
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [sum_eq_single o]
          · simpa using h.1 o
          · intro b _ hb
            simp [hb]
          · simp
        · rw [sum_comm]
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [sum_eq_single o]
          · simpa using h.2 o
          · intro b _ hb
            simp [hb]
          · simp

end Lemmas

section Setup

variable {a A K C₁ : ℝ} {X : Type} [Fintype X] [DecidableEq X] {d J : X → X → ℝ} {c m g : ℝ} {t : ℝ}

theorem Bonds.leg (h : Bonds a A K C₁ d c J m g) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    KerBound d c (leg (bondLaw g J m t) J) (C₁ * K) := (h.pair t ht).mul h.dist h.rate h.bond hC₁ hK

theorem Bonds.nonneg (h : Bonds a A K C₁ d c J m g) (ht : t ∈ Set.Icc (0 : ℝ) 1) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (hι : Fintype.card ι = 2 * n) (x : ι → X) : 0 ≤ signedCumulant (bondLaw g J m t) x :=
  FixedLength.bond_nonneg h.coupling.1 h.bond_nonneg h.bond_symm ht.1 x (by simp [hι]) (by omega)

/-- The two-point function, as a function of configurations. -/
theorem Bonds.pinBound_two (h : Bonds a A K C₁ d c J m g) (ht : t ∈ Set.Icc (0 : ℝ) 1) {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 2) :
    PinBound d c (fun x : ι → X => signedCumulant (bondLaw g J m t) x) C₁ := by
  have h1 : PinBound d c (fun x : Fin 2 → X => signedCumulant (bondLaw g J m t) x) C₁ := by
    refine (pinBound_pair h.dist h.rate (h.pair t ht)).mono (fun x => le_of_eq (congrArg _ ?_)) le_rfl
    rw [← cumulant_pair h.coupling.1]
    congr 1
    funext i
    fin_cases i <;> rfl
  have e := Fintype.equivFinOfCardEq hι
  refine (h1.reindex e).mono (fun x => le_of_eq (congrArg _ ?_)) le_rfl
  exact (FlowEquations.signedCumulant_comp_equiv _ e.symm x).symm

/-- The cumulants without bonds. -/
theorem Bonds.start (h : Bonds a A K C₁ d c J m g) {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → X) → ℝ} {C : ℝ}
    (h0 : ∀ x i j, x i ≠ x j → F x = 0) (h1 : ∀ z, |F fun _ => z| ≤ C) : PinBound d c F C := pinBound_of_const h.dist h0 h1

private theorem middle_bound (h : Bonds a A K C₁ d c J m g) (hK : 0 ≤ K) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hι : Fintype.card ι = 2 * (n + 1)) {C : ℝ} (hC : 0 ≤ C)
    (ih : ∀ r, 1 ≤ r → r ≤ n → ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = 2 * r →
      PinBound d c (fun x : κ → X => signedCumulant (bondLaw g J m t) x) (C * g ^ (r - 1))) :
    PinBound d c (middleSum (bondLaw g J m t) J : (ι → X) → ℝ) (2 ^ (2 * (n + 1)) * (K * C * C) * g ^ n) := by
  have hg := h.coupling.1
  have h1 := PinBound.sum (d := d) (c := c) (univ.filter fun B : Finset ι => Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι)
    (F := fun B => joinSum J B Bᶜ (fun z => signedCumulant (bondLaw g J m t) z) (fun z => signedCumulant (bondLaw g J m t) z)) (C := fun _ => K * C * C * g ^ n)
    fun B hB => by
      obtain ⟨-, ⟨k, hk⟩, h3, h4⟩ := mem_filter.1 hB
      have h5 := card_add_card_compl B
      have h6 := ih (k + 1) (by omega) (by omega) (Option B) (by rw [Fintype.card_option, Fintype.card_coe]; omega)
      have h7 := ih (n + 1 - k) (by omega) (by omega) (Option (Bᶜ : Finset ι)) (by rw [Fintype.card_option, Fintype.card_coe]; omega)
      have h8 := h6.joinSum h.dist h.rate h.bond (fun i => by simp [em]) h7 hK (by positivity) (by positivity)
      refine h8.mono (fun _ => le_rfl) (le_of_eq ?_)
      have h9 : g ^ n = g ^ (k + 1 - 1) * g ^ (n + 1 - k - 1) := by rw [← pow_add]; congr 1; omega
      rw [h9]
      ring
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 := h1.const_mul (1 / 2)
  refine h2.mono (fun _ => le_rfl) ?_
  have h3 : ((#(univ.filter fun B : Finset ι => Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι) : ℕ) : ℝ) ≤ 2 ^ (2 * (n + 1)) := by
    have h4 := card_le_univ (univ.filter fun B : Finset ι => Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι)
    have h6 : #(univ.filter fun B : Finset ι => Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι) ≤ 2 ^ (2 * (n + 1)) :=
      h4.trans_eq (Fintype.card_finset.trans (congrArg (2 ^ ·) hι))
    exact_mod_cast h6
  have h5 : 0 ≤ K * C * C * g ^ n := by positivity
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc _ ≤ 1 / 2 * (2 ^ (2 * (n + 1)) * (K * C * C * g ^ n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h5) (by norm_num)
    _ ≤ 1 * (2 ^ (2 * (n + 1)) * (K * C * C * g ^ n)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem contactSum_nonneg (h : Bonds a A K C₁ d c J m g) (ht : t ∈ Set.Icc (0 : ℝ) 1) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hι : Fintype.card ι = 2 * n) (x : ι → X) :
    0 ≤ contactSum J (fun z => signedCumulant (bondLaw g J m t) z) x :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (h.bond_nonneg a b) (h.nonneg ht (n := n + 1) (by omega) (by simp [hι]; ring) _)

/-- The function `V_n` without bonds has the size `O(g^{n-1})`. -/
private theorem start_bound {C : ℝ} {n : ℕ} (hC : ∀ mbar ∈ Set.Icc a A, ∀ g ∈ Set.Ioc (0 : ℝ) 1,
    |signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -mbar) 0) (fun _ : Fin (2 * n) => ())| ≤ C * g ^ (n - 1))
    (h : Bonds a A K C₁ d c J m g) {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 2 * n) :
    PinBound d c (fun x : ι → X => signedCumulant (bondLaw g J m 0) x) (|C| * g ^ (n - 1)) := by
  have hg := h.coupling.1
  have hg' := ENNReal.ofReal_pos.2 hg
  refine h.start (fun x i j hij => ?_) fun z => ?_
  · rw [bondLaw_zero]
    exact free_cumulant_eq_zero hg' _ x hij
  · rw [bondLaw_zero, free_cumulant_const hg']
    have e := Fintype.equivFinOfCardEq hι
    have h1 := FlowEquations.signedCumulant_comp_equiv (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) e (fun _ : Fin (2 * n) => ())
    have h2 : (fun _ : Fin (2 * n) => ()) ∘ e = fun _ : ι => () := rfl
    rw [h2] at h1
    rw [h1]
    exact (hC m h.mass g h.coupling).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

end Setup

/-- **The size of the cumulants** (e.flow.smallg, line 1963). -/
theorem exists_size (a A K C₁ : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r, 1 ≤ r → r ≤ n → ∀ (X : Type) [Fintype X] [DecidableEq X] (d J : X → X → ℝ) (c m g : ℝ), Bonds a A K C₁ d c J m g → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 2 * r → PinBound d c (fun x : ι → X => signedCumulant (bondLaw g J m t) x) (C * g ^ (r - 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨C₁, hC₁, fun r h1 h2 X _ _ d J c m g h t ht ι _ _ hι => ?_⟩
    obtain rfl : r = 1 := by omega
    simpa using h.pinBound_two ht hι
  | succ n hn ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨Cv, hCv⟩ := oneSpinCumulants a A ha (n + 1) (by omega)
    set L : ℝ := (2 * (n + 1) : ℕ) * (C₁ * K) with hL
    have hL0 : 0 ≤ L := by positivity
    set D : ℝ := 2 ^ (2 * (n + 1)) * (K * C * C) with hD
    have hD0 : 0 ≤ D := by positivity
    set C' := Real.exp (L + 1) * (|Cv| + D) with hC'
    have hC'0 : 0 ≤ C' := by positivity
    refine ⟨C + C', by positivity, fun r h1 h2 X _ _ d J c m g h t ht ι _ _ hι => ?_⟩
    have hg := h.coupling.1
    rcases Nat.lt_or_ge n r with hr | hr
    · obtain rfl : r = n + 1 := by omega
      have h3 := gronwall (d := d) (c := c) (K := L) (N := |Cv| * g ^ n) (D := D * g ^ n) (F := fun t (x : ι → X) => signedCumulant (bondLaw g J m t) x)
        (G := fun t x => edgeOp (leg (bondLaw g J m t) J) (fun z => signedCumulant (bondLaw g J m t) z) x + middleSum (bondLaw g J m t) J x)
        hL0 (by positivity) (by positivity) (fun t _ x => hasDerivAt_cumulant hg h.bond_symm (by omega) hι x t) (fun t ht x => ⟨fun _ => ?_, fun h' => ?_⟩)
        (fun t ht B hB hF => ?_) ?_ t ht
      · refine h3.mono (fun _ => le_rfl) ?_
        rw [Nat.add_sub_cancel]
        have h4 : Real.exp (L + 1) * (|Cv| * g ^ n + D * g ^ n) = C' * g ^ n := by rw [hC']; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)
      · have h4 := contactSum_nonneg h ht hι x
        linarith
      · exact absurd (h.nonneg ht (by omega) hι x) (not_le.2 h')
      · refine PinBound.add ((hF.edgeOp h.dist h.rate (h.leg hK hC₁ ht) (by positivity) hB).mono (fun _ => le_rfl) (le_of_eq ?_))
          (middle_bound h hK hι hC fun r h1 h2 κ _ _ hκ => ih r h1 h2 X d J c m g h t ht κ hκ)
        rw [hι, hL]
        ring
      · exact start_bound (n := n + 1) (fun m hm g hg => (hCv m hm g hg).2.1) h hι
    · refine (ih r h1 hr X d J c m g h t ht ι hι).mono (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Phi44Eps.Proofs.FixedLength
