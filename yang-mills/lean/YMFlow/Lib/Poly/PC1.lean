module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.MinMax
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Basic
public import YMFlow.Defs.Field
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.LatticeSym.PC1
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.S12Poly
public import YMFlow.Paper.Defs.S8Heat

/-!
# Weighted norms of polynomial kernels: heat, Laplacian, substitution and bracket bounds

Collected from the proofs named
in each part below, text unchanged except for the names of the declarations it uses.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Poly

/-! From `YMFlow.M2.Proofs.PolyBridge.Norm`. -/

section PolyBridgeNorm

open Finset
open YMFlow YMFlow.M2

section Gen

variable {N : ℕ} {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] (pos : X → Pt R) (Ys : Finset (Pt R))

/-- The largest distance of a slot of the tuple from the anchor set. -/
def rad {d : ℕ} (s : Fin d → X × LieIdx N) : ℕ := posRadius pos Ys (fun i => (s i).1)

/-- The weighted `ℓ¹` norm of a kernel, with the extra radius `ρ₀`. -/
def nrm (r : ℝ) (ρ0 : ℕ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) : ℝ :=
  ∑ s, Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * |F s|

/-- The norm of the kernels of degree at most `D`. -/
def tot (r : ℝ) (ρ0 : ℕ) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ range (D + 1), nrm pos Ys r ρ0 (P d)

variable {pos Ys}

theorem nrm_nonneg (r : ℝ) (ρ0 : ℕ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) : 0 ≤ nrm pos Ys r ρ0 F :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

theorem tot_nonneg (r : ℝ) (ρ0 : ℕ) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) (D : ℕ) :
    0 ≤ tot pos Ys r ρ0 P D :=
  Finset.sum_nonneg fun _ _ => nrm_nonneg _ _ _

theorem nrm_zero (r : ℝ) (ρ0 : ℕ) {d : ℕ} : nrm pos Ys (N := N) r ρ0 (fun _ : Fin d → X × LieIdx N => 0) = 0 := by
  simp [nrm]

theorem nrm_le_tot (r : ℝ) (ρ0 : ℕ) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) {d D : ℕ} (h : d ≤ D) :
    nrm pos Ys r ρ0 (P d) ≤ tot pos Ys r ρ0 P D :=
  Finset.single_le_sum (f := fun d => nrm pos Ys r ρ0 (P d)) (fun _ _ => nrm_nonneg _ _ _)
    (Finset.mem_range.2 (by omega))

theorem nrm_const_mul (r : ℝ) (ρ0 : ℕ) {d : ℕ} (c : ℝ) (F : (Fin d → X × LieIdx N) → ℝ) :
    nrm pos Ys r ρ0 (fun s => c * F s) = |c| * nrm pos Ys r ρ0 F := by
  simp only [nrm, abs_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem nrm_sum_le (r : ℝ) (ρ0 : ℕ) {d : ℕ} {ι : Type} (S : Finset ι) (F : ι → (Fin d → X × LieIdx N) → ℝ) :
    nrm pos Ys r ρ0 (fun s => ∑ k ∈ S, F k s) ≤ ∑ k ∈ S, nrm pos Ys r ρ0 (F k) := by
  simp only [nrm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le

theorem exp_le_exp_of {r r' : ℝ} {n n' : ℕ} (hr : 0 ≤ r) (hrr : r ≤ r') (hn : n ≤ n') :
    Real.exp (r * n) ≤ Real.exp (r' * n') := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

omit [Fintype X] in
theorem le_rad {d : ℕ} (s : Fin d → X × LieIdx N) (i : Fin d) : posDistTo Ys (pos (s i).1) ≤ rad pos Ys s :=
  Finset.le_sup (f := fun i => posDistTo Ys (pos (s i).1)) (mem_univ i)

omit [Fintype X] in
theorem rad_le {d : ℕ} {s : Fin d → X × LieIdx N} {n : ℕ} (h : ∀ i, posDistTo Ys (pos (s i).1) ≤ n) :
    rad pos Ys s ≤ n := by
  unfold rad posRadius
  exact Finset.sup_le fun i _ => h i

omit [Fintype X] in
theorem rad_cons {d : ℕ} (a : X × LieIdx N) (s : Fin d → X × LieIdx N) :
    rad pos Ys (Fin.cons a s : Fin (d + 1) → X × LieIdx N) = Max.max (posDistTo Ys (pos a.1)) (rad pos Ys s) := by
  refine le_antisymm (rad_le fun i => ?_) (max_le ?_ (rad_le fun i => ?_))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact le_max_left _ _
    · simp only [Fin.cons_succ]; exact (le_rad s j).trans (le_max_right _ _)
  · have := le_rad (pos := pos) (Ys := Ys) (Fin.cons a s : Fin (d + 1) → X × LieIdx N) 0
    simpa using this
  · have := le_rad (pos := pos) (Ys := Ys) (Fin.cons a s : Fin (d + 1) → X × LieIdx N) i.succ
    simpa using this

omit [Fintype X] in
theorem rad_perm {d : ℕ} (s : Fin d → X × LieIdx N) (σ : Equiv.Perm (Fin d)) :
    rad pos Ys (s ∘ σ) = rad pos Ys s :=
  le_antisymm (rad_le fun i => le_rad s (σ i)) (rad_le fun i => by
    have := le_rad (pos := pos) (Ys := Ys) (s ∘ σ) (σ.symm i)
    simpa using this)

/-- Precomposition with a permutation of the slots. -/
def permEquiv {S : Type} {d : ℕ} (σ : Equiv.Perm (Fin d)) : (Fin d → S) ≃ (Fin d → S) where
  toFun s := s ∘ σ
  invFun s := s ∘ σ.symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem sum_inj_le {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Injective f) {g : β → ℝ}
    (hg : ∀ b, 0 ≤ g b) : ∑ a, g (f a) ≤ ∑ b, g b := by
  classical
  rw [← Finset.sum_image (f := g) (fun a _ b _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hg b

theorem sum_pairs {Y Z : Type} [Fintype Y] [Fintype Z] {d : ℕ} (g : (Fin d → Y × Z) → ℝ) :
    ∑ s, g s = ∑ y : Fin d → Y, ∑ α : Fin d → Z, g (fun i => (y i, α i)) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Y) (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

end Gen

section Ops

variable {N : ℕ} {Fi Co R : Type} [Fintype Fi] [Fintype Co] [CommRing R] [CoordAbs R]
  {pos : Fi ⊕ Co → Pt R} {Ys : Finset (Pt R)}

theorem nrm_sym_le (r : ℝ) (ρ0 : ℕ) {d : ℕ} (F : MKern Fi Co N d) :
    nrm pos Ys r ρ0 (MKern.sym F) ≤ nrm pos Ys r ρ0 F := by
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h1 : ∀ s, |MKern.sym F s| ≤ (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), |F (s ∘ σ)| := fun s => by
    rw [MKern.sym, abs_mul, abs_of_pos (inv_pos.2 hf)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hf).le
  have h2 : ∀ σ : Equiv.Perm (Fin d), ∑ s, Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * |F (s ∘ σ)| =
      nrm pos Ys r ρ0 F := fun σ =>
    Fintype.sum_equiv (permEquiv σ) _ _ fun s => by
      simp only [permEquiv, Equiv.coe_fn_mk, rad_perm]
  calc nrm pos Ys r ρ0 (MKern.sym F)
      ≤ ∑ s, Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) *
          ((d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), |F (s ∘ σ)|) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (Real.exp_pos _).le
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ s,
          Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * |F (s ∘ σ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ = nrm pos Ys r ρ0 F := by
        simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp

omit [Fintype Fi] [Fintype Co] in
theorem rad_le_traceArg {d : ℕ} (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N) :
    rad pos Ys s ≤ rad pos Ys (traceArg t s) := by
  unfold traceArg
  rw [rad_cons, rad_cons]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem nrm_lap_le {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) {Γ : Fi → Fi → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ x y, |Γ x y| ≤ C) {d : ℕ} (F : MKern Fi Co N (d + 2)) :
    nrm pos Ys r ρ0 (MKern.lap Γ F) ≤ ((d + 2) * (d + 1) / 2 * C) * nrm pos Ys r ρ0 F := by
  have hk : (0 : ℝ) ≤ ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 := by positivity
  have h1 : ∀ s, |MKern.lap Γ F s| ≤ ((d + 2) * (d + 1) / 2 * C) *
      ∑ t : Fi × Fi × LieIdx N, |F (traceArg t s)| := fun s => by
    rw [MKern.lap, MKern.trace, tsum_fintype, abs_mul, abs_of_nonneg hk, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hk
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΓ _ _) (abs_nonneg _)
  calc nrm pos Ys r ρ0 (MKern.lap Γ F)
      ≤ ∑ s, Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * (((d + 2) * (d + 1) / 2 * C) *
          ∑ t : Fi × Fi × LieIdx N, |F (traceArg t s)|) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (Real.exp_pos _).le
    _ ≤ ((d + 2) * (d + 1) / 2 * C) * ∑ p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N),
          Real.exp (r * (Max.max ρ0 (rad pos Ys (traceArg p.1 p.2)) : ℕ)) * |F (traceArg p.1 p.2)| := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [mul_left_comm, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right (exp_le_exp_of hr le_rfl ?_) (abs_nonneg _)
        exact max_le_max le_rfl (rad_le_traceArg t s)
    _ ≤ ((d + 2) * (d + 1) / 2 * C) * nrm pos Ys r ρ0 F :=
        mul_le_mul_of_nonneg_left (sum_inj_le (f := fun p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N) =>
          traceArg p.1 p.2) YMFlow.Lib.Misc.traceArg_injective (g := fun s => Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * |F s|)
          fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by positivity)

theorem nrm_iter_le {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) {Γ : Fi → Fi → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ x y, |Γ x y| ≤ C) (Q : MFam Fi Co N) (D : ℕ) :
    ∀ k d, d + 2 * k ≤ D → nrm pos Ys r ρ0 (((MFam.lapF Γ)^[k] Q.symF) d) ≤
      (C * (D + 2) ^ 2 + 1) ^ k * nrm pos Ys r ρ0 (Q (d + 2 * k))
  | 0, d, _ => by simpa [MFam.symF] using nrm_sym_le r ρ0 (Q d)
  | k + 1, d, h => by
    rw [Function.iterate_succ_apply']
    have ih := nrm_iter_le hr ρ0 hC hΓ Q D k (d + 2) (by omega)
    have hd : ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 * C ≤ C * (D + 2) ^ 2 + 1 := by
      have : (d : ℝ) ≤ D := by exact_mod_cast (show d ≤ D by omega)
      have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have h3 : ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 ≤ (D + 2) ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 hC
      linarith
    calc nrm pos Ys r ρ0 (MFam.lapF Γ ((MFam.lapF Γ)^[k] Q.symF) d)
        ≤ (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 * C) *
            nrm pos Ys r ρ0 (MKern.sym (((MFam.lapF Γ)^[k] Q.symF) (d + 2))) :=
          nrm_lap_le hr ρ0 hC hΓ _
      _ ≤ (C * (D + 2) ^ 2 + 1) * ((C * (D + 2) ^ 2 + 1) ^ k * nrm pos Ys r ρ0 (Q (d + 2 + 2 * k))) :=
          mul_le_mul hd ((nrm_sym_le r ρ0 _).trans ih) (nrm_nonneg _ _ _) (by positivity)
      _ = (C * (D + 2) ^ 2 + 1) ^ (k + 1) * nrm pos Ys r ρ0 (Q (d + 2 * (k + 1))) := by
          rw [show d + 2 + 2 * k = d + 2 * (k + 1) by ring, pow_succ]
          ring

/-- The constant of the heat bound. -/
def heatC (C : ℝ) (D : ℕ) : ℝ := (D + 1) * (C * (D + 2) ^ 2 + 1) ^ D

theorem heatC_nonneg {C : ℝ} (hC : 0 ≤ C) (D : ℕ) : 0 ≤ heatC C D := by
  unfold heatC; positivity

theorem nrm_heat_le {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) {Γ : Fi → Fi → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ x y, |Γ x y| ≤ C) {Q : MFam Fi Co N} {D : ℕ} (hQ : Q.DegLE D) {t : ℝ} (ht : |t| ≤ 1) (d : ℕ) :
    nrm pos Ys r ρ0 (MFam.heat Γ t Q d) ≤ heatC C D * tot pos Ys r ρ0 Q D := by
  have e : MFam.heat Γ t Q d = fun s => ∑ k ∈ range (D + 1),
      t ^ k / k.factorial * ((MFam.lapF Γ)^[k] Q.symF) d s := funext (heat_eq_sum Γ t hQ d)
  have hM : (1 : ℝ) ≤ C * (D + 2) ^ 2 + 1 := by nlinarith
  rw [e]
  refine (nrm_sum_le r ρ0 _ _).trans ?_
  simp only [nrm_const_mul]
  calc ∑ k ∈ range (D + 1), |t ^ k / k.factorial| * nrm pos Ys r ρ0 (((MFam.lapF Γ)^[k] Q.symF) d)
      ≤ ∑ _k ∈ range (D + 1), (C * (D + 2) ^ 2 + 1) ^ D * tot pos Ys r ρ0 Q D := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ D := by simp only [mem_range] at hk; omega
        have hc : |t ^ k / k.factorial| ≤ 1 := by
          rw [abs_div, abs_pow, Nat.abs_cast]
          exact div_le_one_of_le₀ ((pow_le_one₀ (abs_nonneg _) ht).trans
            (Nat.one_le_cast.2 (Nat.factorial_pos k))) (Nat.cast_nonneg _)
        refine (mul_le_of_le_one_left (nrm_nonneg _ _ _) hc).trans ?_
        by_cases hdk : d + 2 * k ≤ D
        · refine (nrm_iter_le hr ρ0 hC hΓ Q D k d hdk).trans ?_
          exact mul_le_mul (pow_le_pow_right₀ hM hk') (nrm_le_tot r ρ0 Q hdk) (nrm_nonneg _ _ _) (by positivity)
        · have h0 : Q.symF (d + 2 * k) = 0 := by
            funext s; simp [MFam.symF, hQ (d + 2 * k) (by omega), MKern.sym]
          rw [YMFlow.Lib.Gaussian.iterate_lapF_eq_zero Γ _ k d h0]
          exact (nrm_zero (N := N) r ρ0).le.trans (mul_nonneg (by positivity) (tot_nonneg _ _ _ _))
    _ = heatC C D * tot pos Ys r ρ0 Q D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, heatC]
        push_cast
        ring

end Ops

end PolyBridgeNorm

/-! From `YMFlow.M2.Proofs.PolyBridge.NormSub`. -/

section PolyBridgeNormSub

open Finset
open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co Y R : Type} [Fintype Fi] [Fintype Co] [Fintype Y] [CommRing R] [CoordAbs R]
  [CoordAbsLaws R] {pos : Fi ⊕ Co → Pt R} {posY : Y → Pt R} {Ys : Finset (Pt R)}

omit [Fintype Fi] [Fintype Co] [Fintype Y] in
theorem weight_subst_le {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) {d : ℕ} (s : Fin d → Y × LieIdx N)
    (e : Fin d → Fi ⊕ Co) :
    Real.exp (r * (Max.max ρ0 (rad posY Ys s) : ℕ)) ≤
      Real.exp (r * (Max.max ρ0 (rad pos Ys (fun i => (e i, (s i).2))) : ℕ)) *
        ∏ i, Real.exp (r * (pdist (pos (e i)) (posY (s i).1) : ℕ)) := by
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr)
  have h : rad posY Ys s ≤ rad pos Ys (fun i => (e i, (s i).2)) + ∑ i, pdist (pos (e i)) (posY (s i).1) := by
    refine rad_le fun i => (YMFlow.Lib.LatticeSym.posDistTo_le Ys (pos (e i)) (posY (s i).1)).trans (Nat.add_le_add ?_ ?_)
    · exact le_rad (pos := pos) (fun i => (e i, (s i).2)) i
    · exact Finset.single_le_sum (f := fun i => pdist (pos (e i)) (posY (s i).1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
  have h' : Max.max ρ0 (rad posY Ys s) ≤ Max.max ρ0 (rad pos Ys (fun i => (e i, (s i).2))) +
      ∑ i, pdist (pos (e i)) (posY (s i).1) := by omega
  exact_mod_cast h'

omit [CoordAbsLaws R] in
theorem abs_subK_le (τ : Fi ⊕ Co → Y → ℝ) {d : ℕ} (F : MKern Fi Co N d) (s : Fin d → Y × LieIdx N) :
    |subK τ F s| ≤ ∑ e : Fin d → Fi ⊕ Co, (∏ i, |τ (e i) (s i).1|) * |F (fun i => (e i, (s i).2))| := by
  unfold subK
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul, Finset.abs_prod]

theorem nrm_subK_le {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) (τ : Fi ⊕ Co → Y → ℝ) {K : ℝ}
    (hK : ∀ a, ∑ y, |τ a y| * Real.exp (r * (pdist (pos a) (posY y) : ℕ)) ≤ K) {d : ℕ} (F : MKern Fi Co N d) :
    nrm posY Ys r ρ0 (subK τ F) ≤ K ^ d * nrm pos Ys r ρ0 F := by
  set g : Fi ⊕ Co → Y → ℝ := fun a y => |τ a y| * Real.exp (r * (pdist (pos a) (posY y) : ℕ)) with hg
  set W : (Fin d → MSlot Fi Co N) → ℝ := fun s => Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * |F s| with hW
  have step1 : ∀ s : Fin d → Y × LieIdx N, Real.exp (r * (Max.max ρ0 (rad posY Ys s) : ℕ)) * |subK τ F s| ≤
      ∑ e : Fin d → Fi ⊕ Co, (∏ i, g (e i) (s i).1) * W (fun i => (e i, (s i).2)) := fun s => by
    refine (mul_le_mul_of_nonneg_left (abs_subK_le τ F s) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hw := weight_subst_le (pos := pos) (posY := posY) (Ys := Ys) hr ρ0 s e
    simp only [hg, hW, Finset.prod_mul_distrib]
    have h0 : 0 ≤ (∏ i, |τ (e i) (s i).1|) * |F (fun i => (e i, (s i).2))| := by positivity
    calc Real.exp (r * (Max.max ρ0 (rad posY Ys s) : ℕ)) * ((∏ i, |τ (e i) (s i).1|) * |F (fun i => (e i, (s i).2))|)
        ≤ (Real.exp (r * (Max.max ρ0 (rad pos Ys (fun i => (e i, (s i).2))) : ℕ)) *
            ∏ i, Real.exp (r * (pdist (pos (e i)) (posY (s i).1) : ℕ))) *
              ((∏ i, |τ (e i) (s i).1|) * |F (fun i => (e i, (s i).2))|) := mul_le_mul_of_nonneg_right hw h0
      _ = _ := by ring
  have step2 : ∀ e : Fin d → Fi ⊕ Co, ∀ α : Fin d → LieIdx N,
      ∑ y : Fin d → Y, (∏ i, g (e i) (y i)) ≤ K ^ d := fun e _ => by
    rw [← Fintype.prod_sum (fun i y => g (e i) y)]
    calc ∏ i, ∑ y, g (e i) y ≤ ∏ _i : Fin d, K :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ => hK (e i)
      _ = K ^ d := by simp
  calc nrm posY Ys r ρ0 (subK τ F)
      ≤ ∑ s : Fin d → Y × LieIdx N, ∑ e : Fin d → Fi ⊕ Co, (∏ i, g (e i) (s i).1) * W (fun i => (e i, (s i).2)) :=
        Finset.sum_le_sum fun s _ => step1 s
    _ = ∑ e : Fin d → Fi ⊕ Co, ∑ α : Fin d → LieIdx N, W (fun i => (e i, α i)) *
          ∑ y : Fin d → Y, (∏ i, g (e i) (y i)) := by
        rw [sum_pairs, Finset.sum_comm]
        conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ e : Fin d → Fi ⊕ Co, ∑ α : Fin d → LieIdx N, W (fun i => (e i, α i)) * K ^ d :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun α _ =>
          mul_le_mul_of_nonneg_left (step2 e α) (by positivity)
    _ = K ^ d * nrm pos Ys r ρ0 F := by
        rw [nrm, sum_pairs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring

omit [Fintype Y] [CoordAbsLaws R] in
theorem sum_inl_le (f : (Fi ⊕ Co) × LieIdx N → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ x : Fi, ∑ α : LieIdx N, f (Sum.inl x, α) ≤ ∑ a, f a := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _)

omit [Fintype Y] [CoordAbsLaws R] in
theorem sum_nrm_dfine_le (r : ℝ) (P : MFam Fi Co N) (d : ℕ) :
    ∑ x : Fi, ∑ α : LieIdx N, nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.dfine P x α d) ≤
      (d + 1) * nrm pos Ys r 0 (P (d + 1)) := by
  set G : (Fin (d + 1) → MSlot Fi Co N) → ℝ := fun s' =>
    Real.exp (r * (Max.max 0 (rad pos Ys s') : ℕ)) * |MKern.sym (P (d + 1)) s'| with hG
  have e1 : ∀ x α, nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.dfine P x α d) =
      (d + 1) * ∑ s : Fin d → MSlot Fi Co N, G (Fin.cons (Sum.inl x, α) s) := fun x α => by
    unfold nrm MFam.dfine
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hG, rad_cons, Nat.zero_max, abs_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
    ring
  simp only [e1, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ x : Fi, ∑ α : LieIdx N, ∑ s : Fin d → MSlot Fi Co N, G (Fin.cons (Sum.inl x, α) s)
      ≤ ∑ a : MSlot Fi Co N, ∑ s : Fin d → MSlot Fi Co N, G (Fin.cons a s) :=
        sum_inl_le (fun a => ∑ s : Fin d → MSlot Fi Co N, G (Fin.cons a s))
          fun a => Finset.sum_nonneg fun _ _ => by positivity
    _ = nrm pos Ys r 0 (MKern.sym (P (d + 1))) := by rw [← YMFlow.Lib.Gaussian.sum_pi_succ]; rfl
    _ ≤ nrm pos Ys r 0 (P (d + 1)) := nrm_sym_le r 0 _

end PolyBridgeNormSub

/-! From `YMFlow.M2.Proofs.PolyBridge.Bound`. -/

section PolyBridgeBound

open Finset
open YMFlow YMFlow.M2

section Gen

variable {N : ℕ} {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] {pos : X → Pt R} {Ys : Finset (Pt R)}

theorem nrm_integral_le (r : ℝ) (ρ0 : ℕ) {d : ℕ} (g : ℝ → (Fin d → X × LieIdx N) → ℝ)
    (hg : ∀ s, Continuous fun ϑ => g ϑ s) {B : ℝ} (hB : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, nrm pos Ys r ρ0 (g ϑ) ≤ B) :
    nrm pos Ys r ρ0 (fun s => ∫ ϑ in (0 : ℝ)..1, g ϑ s) ≤ B := by
  have hc : Continuous fun ϑ => nrm pos Ys r ρ0 (g ϑ) := by
    unfold nrm
    exact continuous_finsetSum _ fun s _ => continuous_const.mul ((hg s).abs)
  calc nrm pos Ys r ρ0 (fun s => ∫ ϑ in (0 : ℝ)..1, g ϑ s)
      ≤ ∑ s, ∫ ϑ in (0 : ℝ)..1, Real.exp (r * (Max.max ρ0 (rad pos Ys s) : ℕ)) * |g ϑ s| := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
          (Real.exp_pos _).le
    _ = ∫ ϑ in (0 : ℝ)..1, nrm pos Ys r ρ0 (g ϑ) := by
        rw [← intervalIntegral.integral_finsetSum (fun s _ => ?_)]
        · rfl
        · exact (continuous_const.mul ((hg s).abs)).intervalIntegrable 0 1
    _ ≤ ∫ _ϑ in (0 : ℝ)..1, B :=
        intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
          intervalIntegrable_const hB
    _ = B := by simp

end Gen

section Br

variable {N : ℕ} {Fi Co R : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] [CommRing R]
  [CoordAbs R] [CoordAbsLaws R] {pos : Fi ⊕ Co → Pt R} {Ys : Finset (Pt R)}

omit [DecidableEq Fi] [DecidableEq Co] [CoordAbsLaws R] in
theorem tot_succ_of_degLE (r : ℝ) (ρ0 : ℕ) {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) :
    tot pos Ys r ρ0 P (D + 1) = tot pos Ys r ρ0 P D := by
  have h0 : nrm pos Ys r ρ0 (P (D + 1)) = 0 := by
    rw [hP (D + 1) (by omega)]
    simp [nrm]
  rw [tot, Finset.sum_range_succ, h0, add_zero]
  rfl

omit [DecidableEq Fi] [DecidableEq Co] [CoordAbsLaws R] in
theorem sum_tot_dfine_le (r : ℝ) {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) :
    ∑ x : Fi, ∑ α : LieIdx N, tot pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.dfine P x α) D ≤
      (D + 1) * tot pos Ys r 0 P D := by
  unfold tot
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  calc ∑ d ∈ range (D + 1), ∑ x : Fi, ∑ α : LieIdx N,
        nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.dfine P x α d)
      ≤ ∑ d ∈ range (D + 1), (D + 1) * nrm pos Ys r 0 (P (d + 1)) := by
        refine Finset.sum_le_sum fun d hd => (sum_nrm_dfine_le r P d).trans ?_
        have : (d : ℝ) ≤ D := by simp only [mem_range] at hd; exact_mod_cast (show d ≤ D by omega)
        exact mul_le_mul_of_nonneg_right (by linarith) (nrm_nonneg _ _ _)
    _ ≤ (D + 1) * ∑ d ∈ range (D + 1), nrm pos Ys r 0 (P d) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := tot_succ_of_degLE (pos := pos) (Ys := Ys) r 0 hP
        unfold tot at h
        rw [← h, Finset.sum_range_succ' (fun d => nrm pos Ys r 0 (P d))]
        exact le_add_of_nonneg_right (nrm_nonneg _ _ _)

theorem nrm_bracket_le {r : ℝ} (hr : 0 ≤ r) (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ x y, |Γ x y| ≤ C) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b, |slotTheta J ϑ a b| * Real.exp (r * (pdist (pos a) (pos b) : ℕ)) ≤ K)
    {Q : MFam Fi Co N} {D : ℕ} (hQ : Q.DegLE D) (ρ0 : ℕ) (a : ℕ) :
    nrm pos Ys r ρ0 (fun s => ∫ ϑ in (0 : ℝ)..1, MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) Q a) s) ≤
      K ^ a * (heatC C D * tot pos Ys r ρ0 Q D) := by
  refine nrm_integral_le r ρ0 _ (fun s => continuous_bracketInt Γ J hQ a s) fun ϑ hϑ => ?_
  rw [substSlots_eq_subK]
  refine (nrm_subK_le hr ρ0 _ (hK ϑ hϑ) _).trans ?_
  have ht : |1 - ϑ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith [hϑ.1, hϑ.2], by nlinarith [hϑ.1, hϑ.2]⟩
  exact mul_le_mul_of_nonneg_left (nrm_heat_le hr ρ0 hC hΓ hQ ht a) (pow_nonneg hK0 a)

theorem sum_nrm_bracket_le {r : ℝ} (hr : 0 ≤ r) (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ x y, |Γ x y| ≤ C) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b, |slotTheta J ϑ a b| * Real.exp (r * (pdist (pos a) (pos b) : ℕ)) ≤ K)
    {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) (a : ℕ) :
    ∑ x : Fi, ∑ α : LieIdx N, nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a) ≤
      K ^ a * (heatC C D * ((D + 1) * tot pos Ys r 0 P D)) := by
  calc ∑ x : Fi, ∑ α : LieIdx N, nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a)
      ≤ ∑ x : Fi, ∑ α : LieIdx N, K ^ a * (heatC C D *
          tot pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.dfine P x α) D) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun α _ =>
          nrm_bracket_le hr Γ J hC hΓ hK0 hK (degLE_mono (dfine_degLE hP x α) (Nat.sub_le D 1)) _ a
    _ = K ^ a * (heatC C D * ∑ x : Fi, ∑ α : LieIdx N,
          tot pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.dfine P x α) D) := by
        simp only [Finset.mul_sum]
    _ ≤ K ^ a * (heatC C D * ((D + 1) * tot pos Ys r 0 P D)) := by
        gcongr
        · exact heatC_nonneg hC D
        · exact sum_tot_dfine_le r hP

end Br

end PolyBridgeBound

/-! From `YMFlow.M2.Proofs.PolyBridge.FeLoc`. -/

section PolyBridgeFeLoc

open Finset MvPolynomial
open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem abs_eval_polyK_le {σ : Type} [Fintype σ] {d : ℕ} (F : (Fin d → σ) → ℝ) {V : σ → ℝ} {ρ : ℝ}
    (hV : ∀ k, |V k| ≤ ρ) : |eval V (YMFlow.Lib.Gaussian.polyK F)| ≤ ρ ^ d * ∑ s, |F s| := by
  rw [YMFlow.Lib.Gaussian.eval_polyK, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, Finset.abs_prod, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc ∏ i, |V (s i)| ≤ ∏ _i : Fin d, ρ := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hV _
    _ = ρ ^ d := by simp

theorem abs_eval_polyF_le {Fi Co : Type} [Fintype Fi] [Fintype Co] (P : MFam Fi Co N) (D : ℕ)
    {V : MSlot Fi Co N → ℝ} {ρ : ℝ} (hV : ∀ k, |V k| ≤ ρ) :
    |eval V (YMFlow.Lib.Gaussian.polyF P D)| ≤ ∑ a ∈ range (D + 1), ρ ^ a * ∑ s, |P a s| := by
  unfold YMFlow.Lib.Gaussian.polyF
  rw [map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => abs_eval_polyK_le _ hV)

theorem abs_cW_le {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) (k : Sl Lc Lf N) : |cW A B k| ≤ ρ := by
  rcases k with ⟨e | f, β⟩
  · rw [cW_apply_inl]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 β, one_mul]
    exact hA e
  · rw [cW_apply_inr]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 β, one_mul]
    exact hB f

theorem sum_abs_le_nrm {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] {pos : X → Pt R} {Ys : Finset (Pt R)}
    {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) :
    ∑ s, |F s| ≤ Real.exp (-(r * ρ0)) * nrm pos Ys r ρ0 F := by
  rw [nrm, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ?_)
  have : (ρ0 : ℝ) ≤ (Max.max ρ0 (rad pos Ys s) : ℕ) := by exact_mod_cast le_max_left _ _
  nlinarith

section Tor

variable {Yset : Finset (Pt (Torus Lf))}

theorem abs_eval_polyF_tot {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ) (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ)
    {V : Sl Lc Lf N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hV : ∀ k, |V k| ≤ ρ) :
    |eval V (YMFlow.Lib.Gaussian.polyF Q D)| ≤
      (1 + ρ) ^ D * (Real.exp (-(r * ρ0)) * tot (posAllT b Lc Lf) Yset r ρ0 Q D) := by
  refine (abs_eval_polyF_le Q D hV).trans ?_
  rw [tot, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : a ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have h1 : ρ ^ a ≤ (1 + ρ) ^ D :=
    (pow_le_pow_left₀ hρ (by linarith) a).trans (pow_le_pow_right₀ (by linarith) ha')
  exact mul_le_mul h1 (sum_abs_le_nrm hr ρ0 _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

variable {r : ℝ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {C K : ℝ} {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}

end Tor

end PolyBridgeFeLoc

end YMFlow.Lib.Poly
