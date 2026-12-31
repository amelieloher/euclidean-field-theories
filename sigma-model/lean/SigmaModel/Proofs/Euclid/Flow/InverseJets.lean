module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.MetricSpace.Contracting

/-! Smooth inverse of identity minus a contraction, and polynomial jet estimates.
Used in finite-time variational equations, P2:L2581 and L2635. -/

public section

namespace SigmaModel.EuclidFlowTools
open Filter Set
open scoped Topology

noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem contDiffAt_inverse {A : R} (hA : IsUnit A) :
    ContDiffAt ℝ (⊤ : ℕ∞) Ring.inverse A := by
  obtain ⟨u, rfl⟩ := hA
  exact contDiffAt_ringInverse ℝ u

private theorem inverse_jets_bound (n : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : R, IsUnit A → ‖Ring.inverse A‖ ≤ D →
      ‖iteratedFDeriv ℝ n Ring.inverse A‖ ≤ C := by
  let U : Set R := {A | IsUnit A}
  have hU : IsOpen U := Units.isOpen
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) Ring.inverse U :=
    fun A hA => (contDiffAt_inverse hA).contDiffWithinAt
  let C := ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i Ring.inverse (1 : R)‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨D * (n.factorial * C * D^n), by positivity, fun A hA hAD => ?_⟩
  let L : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R (Ring.inverse A)
  let Q : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R).flip (Ring.inverse A)
  have hL : ‖L‖ ≤ D := (ContinuousLinearMap.opNorm_mul_apply_le ..).trans hAD
  have hQ : ‖Q‖ ≤ D := ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    (fun x => (norm_mul_le x (Ring.inverse A)).trans
      ((mul_le_mul_of_nonneg_left hAD (norm_nonneg x)).trans_eq (mul_comm ..)))
  have hLA : L A = 1 := Ring.inverse_mul_cancel A hA
  have he : Ring.inverse = Q ∘ Ring.inverse ∘ L := by
    funext x
    change Ring.inverse x = Ring.inverse (Ring.inverse A * x) * Ring.inverse A
    have hAi : IsUnit (Ring.inverse A) := by
      obtain ⟨a,rfl⟩ := hA
      exact ⟨a⁻¹,(Ring.inverse_unit a).symm⟩
    rw [Ring.inverse_mul (Or.inl hAi), Ring.inverse_inverse hA,
      mul_assoc, Ring.mul_inverse_cancel A hA, mul_one]
  have hloc : ContDiffAt ℝ (⊤ : ℕ∞) (Ring.inverse ∘ L) A :=
    (contDiffAt_inverse (show IsUnit (L A) by rw [hLA]; exact isUnit_one)).comp A
      L.contDiff.contDiffAt
  rw [he]
  refine (Q.norm_iteratedFDeriv_comp_left hloc (by simp)).trans ?_
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hmem : A ∈ L ⁻¹' U := by change IsUnit (L A); rw [hLA]; exact isUnit_one
  have h := norm_iteratedFDerivWithin_comp_le hu L.contDiff.contDiffOn
    (by simp : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    hU.uniqueDiffOn hpre.uniqueDiffOn (fun _ h => h) hmem (C := C) (D := D)
    (fun i hi => by
      have hmem' : L A ∈ U := hmem
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((contDiffAt_inverse hmem').of_le (by simp)) hmem', hLA]
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j Ring.inverse (1 : R)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega)))
    (fun i hi _ => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn L.contDiff.contDiffAt hmem]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [← norm_iteratedFDeriv_fderiv]
      have heL : fderiv ℝ L = fun _ => L := funext fun x => L.fderiv
      rw [heL]
      cases j with
      | zero => simpa [norm_iteratedFDeriv_zero] using hL
      | succ j =>
        rw [iteratedFDeriv_succ_const]
        simp only [Pi.zero_apply, norm_zero]
        positivity)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn (hloc.of_le (by simp)) hmem] at h
  exact mul_le_mul hQ h (norm_nonneg _) (by linarith)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
private theorem finite_growth (n : ℕ) (a : ℕ → E → ℝ)
    (h : ∀ i ≤ n, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, a i x ≤ C*(1+‖x‖)^k) :
    ∃ C : ℝ, ∃ k : ℕ, 1 ≤ C ∧ ∀ i ≤ n, ∀ x, a i x ≤ C*(1+‖x‖)^k := by
  induction n with
  | zero =>
    obtain ⟨C,k,hC,hb⟩ := h 0 le_rfl
    refine ⟨max 1 C,k,le_max_left ..,fun i hi x => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact (hb x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  | succ n ih =>
    obtain ⟨C,k,hC,hb⟩ := ih fun i hi => h i (by omega)
    obtain ⟨D,l,hD,hd⟩ := h (n+1) le_rfl
    refine ⟨max C D,max k l,hC.trans (le_max_left ..),fun i hi x => ?_⟩
    by_cases h' : i ≤ n
    · refine (hb i h' x).trans ?_
      gcongr <;> first | exact le_max_left .. | linarith [norm_nonneg x]
    · have he : i = n+1 := by omega
      rw [he]
      refine (hd x).trans ?_
      gcongr <;> first | exact le_max_right .. | linarith [norm_nonneg x]

/-- Polynomial jet bounds pass through composition when both sets of derivatives
are bounded by polynomials in the original input norm. -/
theorem polynomial_comp_at_order {f : E → F} {g : F → G} {U : Set F}
    (hU : IsOpen U) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hmap : range f ⊆ U) (n : ℕ)
    (hfj : ∀ i ≤ n, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C*(1+‖x‖)^k)
    (hgj : ∀ i ≤ n, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C*(1+‖x‖)^k) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ C*(1+‖x‖)^k := by
  obtain ⟨C,k,hC,hc⟩ := finite_growth n _ hgj
  obtain ⟨D,l,hD,hd⟩ := finite_growth n _ hfj
  refine ⟨n.factorial*C*D^n,k+l*n,by positivity,fun x => ?_⟩
  have hb : 1 ≤ D*(1+‖x‖)^l := by
    exact one_le_mul_of_one_le_of_one_le hD
      (one_le_pow₀ (by linarith [norm_nonneg x] : 1 ≤ 1+‖x‖))
  have hmem : f x ∈ U := hmap (mem_range_self x)
  have hh := norm_iteratedFDeriv_comp_le' hmap hU.uniqueDiffOn hg hf
    (by simp : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)) x
    (C := C*(1+‖x‖)^k) (D := D*(1+‖x‖)^l)
    (fun i hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (((hg _ hmem).contDiffAt (hU.mem_nhds hmem)).of_le (by simp)) hmem]
      exact hc i hi x)
    (fun i hi hi' => (hd i hi' x).trans (le_self_pow₀ hb (by omega)))
  refine hh.trans_eq ?_
  rw [mul_pow, pow_add, pow_mul]
  ring

section ContractionInverse

variable [CompleteSpace E] {B S : E → E} {L : NNReal}
  (hL : LipschitzWith L B) (hLt : L < 1)

include hL hLt

omit [NormedSpace ℝ E] in
private theorem inverse_contraction_exists :
    ∃ S : E → E, (∀ x, S x = x + B (S x)) ∧ (∀ y, S (y-B y) = y) := by
  let hc (x : E) : ContractingWith L (fun y => x + B y) :=
    ⟨hLt, LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_add_left]
      exact hL.dist_le_mul y z⟩
  let S (x : E) := (hc x).fixedPoint
  refine ⟨S, fun x => ((hc x).fixedPoint_isFixedPt).symm, fun y => ?_⟩
  symm
  exact (hc (y-B y)).fixedPoint_unique (by
    change y-B y+B y = y
    abel)

private theorem contraction_deriv_unit (x : E) : IsUnit (1 - fderiv ℝ B x) :=
  IsUnit.one_sub_of_norm_lt_one
    ((norm_fderiv_le_of_lipschitz ℝ hL).trans_lt (by exact_mod_cast hLt))

private theorem contraction_inverse_smooth (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (hs : ∀ x, S x = x + B (S x)) (hl : ∀ y, S (y-B y) = y) :
    ContDiff ℝ (⊤ : ℕ∞) S ∧
      ∀ x, fderiv ℝ S x = Ring.inverse (1 - fderiv ℝ B (S x)) := by
  let F : E → E := fun y => y - B y
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_id.sub hB
  have hFS (x : E) : F (S x) = x := by
    dsimp [F]
    nth_rw 1 [hs x]
    abel
  have h (x : E) : ContDiffAt ℝ (⊤ : ℕ∞) S x ∧
      fderiv ℝ S x = Ring.inverse (1 - fderiv ℝ B (S x)) := by
    obtain ⟨a,ha⟩ := contraction_deriv_unit hL hLt (S x)
    let e := ContinuousLinearEquiv.ofUnit a
    have hdF : HasFDerivAt F (e : E →L[ℝ] E) (S x) := by
      change HasFDerivAt F (a : E →L[ℝ] E) (S x)
      rw [ha]
      exact (hasFDerivAt_id (S x)).sub ((hB.differentiable (by simp) _).hasFDerivAt)
    have hstrict := hF.contDiffAt.hasStrictFDerivAt' hdF (by simp)
    have heq := hstrict.localInverse_unique (g := S) (Eventually.of_forall hl)
    have hc := (hF.contDiffAt.to_localInverse hdF (by simp)).congr_of_eventuallyEq heq
    have hd := hstrict.to_localInverse.hasFDerivAt.congr_of_eventuallyEq heq
    rw [hFS] at hc hd
    refine ⟨hc, hd.fderiv.trans ?_⟩
    rw [← ha, Ring.inverse_unit]
    rfl
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (h x).1, fun x => (h x).2⟩

private theorem contraction_inv_norm (x : E) :
    ‖Ring.inverse (1 - fderiv ℝ B x)‖ ≤ 1/(1-(L : ℝ)) := by
  let A := fderiv ℝ B x
  let R := Ring.inverse (1 - A)
  have hA : ‖A‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
  have hU : IsUnit (1-A) := contraction_deriv_unit hL hLt x
  have hR : (1-A)*R = 1 := Ring.mul_inverse_cancel _ hU
  have he : R = 1 + A*R := by rw [sub_mul, one_mul] at hR; rw [← hR]; abel
  have h := calc
    ‖R‖ = ‖1+A*R‖ := congrArg norm he
    _ ≤ ‖(1 : E →L[ℝ] E)‖+‖A*R‖ := norm_add_le _ _
    _ ≤ 1+(L : ℝ)*‖R‖ := add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg R)))
  have hpos : 0 < 1-(L : ℝ) := by exact_mod_cast (sub_pos.mpr hLt : 0 < (1 : ℝ)-(L : ℝ))
  exact (le_div_iff₀ hpos).mpr (by nlinarith)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem inverse_contraction_growth (hs : ∀ x, S x = x+B (S x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖S x‖ ≤ C*(1+‖x‖) := by
  have hpos : 0 < 1-(L : ℝ) := by exact_mod_cast (sub_pos.mpr hLt : 0 < (1 : ℝ)-(L : ℝ))
  refine ⟨(1+‖B 0‖)/(1-(L : ℝ)), by positivity, fun x => ?_⟩
  have h := calc
    ‖S x‖ = ‖x+B (S x)‖ := congrArg norm (hs x)
    _ ≤ ‖x‖+‖B (S x)‖ := norm_add_le .. 
    _ ≤ ‖x‖+(‖B (S x)-B 0‖+‖B 0‖) := by
      gcongr
      exact (norm_add_le (B (S x)-B 0) (B 0)).trans_eq' (by rw [sub_add_cancel])
    _ ≤ ‖x‖+((L : ℝ)*‖S x‖+‖B 0‖) := by
      gcongr
      simpa using hL.norm_sub_le (S x) 0
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith [norm_nonneg (B 0), norm_nonneg x]

private theorem contraction_inverse_jets
    (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (hj : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ r B z‖ ≤ C*(1+‖z‖)^k)
    (hs : ∀ x, S x = x+B (S x)) (hl : ∀ y, S (y-B y) = y) :
    ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ r S x‖ ≤ C*(1+‖x‖)^k := by
  obtain ⟨hS,hSd⟩ := contraction_inverse_smooth hL hLt hB hs hl
  obtain ⟨C₀,hC₀,hS₀⟩ := inverse_contraction_growth hL hLt hs
  let g : E → E →L[ℝ] E := fun y => 1-fderiv ℝ B y
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.sub (hB.fderiv_right (by simp))
  have hgj (i : ℕ) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ i g (S x)‖ ≤ C*(1+‖x‖)^k := by
    obtain ⟨C,k,hC,h⟩ := hj (i+1)
    refine ⟨1+C*(1+C₀)^k,k,by positivity,fun x => ?_⟩
    change ‖iteratedFDeriv ℝ i ((fun _ : E => (1 : E →L[ℝ] E)) - fderiv ℝ B) (S x)‖ ≤ _
    rw [iteratedFDeriv_sub contDiff_const (hB.fderiv_right (by simp))]
    have hconst : ‖iteratedFDeriv ℝ i (fun _ : E => (1 : E →L[ℝ] E)) (S x)‖ ≤ 1 := by
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact ContinuousLinearMap.norm_id_le
      | succ i => simp [iteratedFDeriv_succ_const]
    have hpow : (1+‖S x‖)^k ≤ ((1+C₀)*(1+‖x‖))^k := by
      gcongr
      nlinarith [hS₀ x, norm_nonneg x]
    have h' : ‖iteratedFDeriv ℝ i (fderiv ℝ B) (S x)‖ ≤
        C*((1+C₀)*(1+‖x‖))^k := by
      rw [norm_iteratedFDeriv_fderiv]
      exact (h (S x)).trans (mul_le_mul_of_nonneg_left hpow hC)
    refine ((norm_sub_le ..).trans (add_le_add hconst h')).trans ?_
    rw [mul_pow]
    have h1 : 1 ≤ (1+‖x‖)^k := one_le_pow₀ (by linarith [norm_nonneg x])
    linarith
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => exact ⟨C₀,1,hC₀,by simpa [norm_iteratedFDeriv_zero] using hS₀⟩
    | succ n =>
      have hAj (i : ℕ) (hi : i ≤ n) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
          ∀ x, ‖iteratedFDeriv ℝ i (g ∘ S) x‖ ≤ C*(1+‖x‖)^k :=
        polynomial_comp_at_order isOpen_univ hS hg.contDiffOn (subset_univ _) i
          (fun j hj => ih j (by omega)) (fun j _ => hgj j)
      let D : ℝ := max 1 (1/(1-(L : ℝ)))
      have hD : 1 ≤ D := le_max_left ..
      have hunit (x : E) : IsUnit (g (S x)) := contraction_deriv_unit hL hLt _
      have hrange : range (g ∘ S) ⊆ {A | IsUnit A} := by rintro _ ⟨x,rfl⟩; exact hunit x
      have hjInv (i : ℕ) (hi : i ≤ n) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
          ∀ x, ‖iteratedFDeriv ℝ i Ring.inverse ((g ∘ S) x)‖ ≤ C*(1+‖x‖)^k := by
        obtain ⟨C,hC,h⟩ := inverse_jets_bound (R := E →L[ℝ] E) i D hD
        exact ⟨C,0,hC,fun x => by
          simpa using h _ (hunit x) ((contraction_inv_norm hL hLt (S x)).trans (le_max_right ..))⟩
      obtain ⟨C,k,hC,h⟩ := polynomial_comp_at_order Units.isOpen (hg.comp hS)
        (fun _ hu => (contDiffAt_inverse hu).contDiffWithinAt) hrange n hAj hjInv
      refine ⟨C,k,hC,fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, funext hSd]
      exact h x

/-- The inverse of identity minus a smooth strict contraction is smooth and
has polynomial jets whenever the contraction has polynomial jets. -/
theorem smooth_contraction_inverse (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (hj : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ r B z‖ ≤ C*(1+‖z‖)^k) :
    ∃ S : E → E, (∀ x, S x = x+B (S x)) ∧ (∀ y, S (y-B y) = y) ∧
      ContDiff ℝ (⊤ : ℕ∞) S ∧
      (∀ x, fderiv ℝ S x = Ring.inverse (1-fderiv ℝ B (S x))) ∧
      ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
        ∀ x, ‖iteratedFDeriv ℝ r S x‖ ≤ C*(1+‖x‖)^k := by
  obtain ⟨S,hs,hl⟩ := inverse_contraction_exists hL hLt
  obtain ⟨hS,hSd⟩ := contraction_inverse_smooth hL hLt hB hs hl
  exact ⟨S,hs,hl,hS,hSd,contraction_inverse_jets hL hLt hB hj hs hl⟩

end ContractionInverse
end
end SigmaModel.EuclidFlowTools
