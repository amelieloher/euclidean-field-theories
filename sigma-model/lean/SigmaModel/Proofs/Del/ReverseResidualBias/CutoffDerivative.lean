module

public import SigmaModel.Statements.Del.ReverseBias
public import SigmaModel.Proofs.Compact.PassExtension.Ambient
public import SigmaModel.Proofs.Compact.PassExtension.Calculus

/-!
# Site derivatives of the cutoff on the reverse draw

P2:L3778–3784 and P2:L3829–3832. In a product of one-site cutoff
functions the derivative at a site differentiates only its own factor.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

/-- A product of site factors with values in ([0,1]) inherits the derivative
bound of the selected factor. Outside the index set, the derivative is zero. -/
theorem coordinate_product_derivative {X E : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset X) (F : X → E → ℝ) (q : X → E) (x : X) (v : E)
    (hF : ∀ y ∈ s, DifferentiableAt ℝ (F y) (q y))
    (hval : ∀ y ∈ s, 0 ≤ F y (q y) ∧ F y (q y) ≤ 1)
    {K : ℝ} (hder : x ∈ s → |fderiv ℝ (F x) (q x) v| ≤ K) :
    |fderiv ℝ (fun q' => ∏ y ∈ s, F y (q' y)) q (Pi.single x v)| ≤
      if x ∈ s then K else 0 := by
  let P (y : X) : (X → E) →L[ℝ] E := ContinuousLinearMap.proj y
  have hFD (y : X) (hy : y ∈ s) :
      HasFDerivAt (fun q' : X → E => F y (q' y))
        ((fderiv ℝ (F y) (q y)).comp (P y)) q :=
    (hF y hy).hasFDerivAt.comp q (P y).hasFDerivAt
  have hprod := HasFDerivAt.finsetProd (u := s) hFD
  rw [hprod.fderiv, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hzero (y : X) (_ : y ∈ s) (hy : y ≠ x) :
      (∏ j ∈ s.erase y, F j (q j)) *
        (fderiv ℝ (F y) (q y)) (P y (Pi.single x v)) = 0 := by
    have he : P y (Pi.single x v) = 0 := by
      change (Pi.single x v : X → E) y = 0
      simp [hy]
    rw [he, map_zero, mul_zero]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, Finset.sum_eq_single_of_mem x hx hzero]
    have hk : P x (Pi.single x v) = v := by
      change (Pi.single x v : X → E) x = v
      simp
    rw [hk, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j hj =>
      (hval j (Finset.mem_of_mem_erase hj)).1)]
    exact (mul_le_mul (Finset.prod_le_one₀
      (fun j hj => (hval j (Finset.mem_of_mem_erase hj)).1)
      (fun j hj => (hval j (Finset.mem_of_mem_erase hj)).2))
      (hder hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [ite_eq_right hx, Finset.sum_eq_zero (fun y hy => hzero y hy (by
      rintro rfl
      exact hx hy)), abs_zero]

/-- The first derivatives of all one-site cutoff factors have a bound independent of the
spin and of the site at which the factor is centred. -/
theorem site_cut_derivative_bound (n : ℕ) (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ q S : Sph n, ∀ d : Amb n, ‖d‖ ≤ 1 →
      |fderiv ℝ (fun a : Amb n => χ.f (‖hat a - (S : Amb n)‖ / v)) q d| ≤ C := by
  let F (z : Amb n × Amb n) := χ.f (‖hat z.1 - z.2‖ / v)
  let A : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  let O : Set (Amb n × Amb n) := {z | z.1 ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun continuous_fst continuous_const
  have hAO : A ⊆ O := fun z hz => norm_ne_zero_iff.mp (by
    have h : ‖z.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.1
    rw [h]; norm_num)
  let R : ℝ → ℝ := fun t => χ.f (t / v)
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := χ.smooth.comp (contDiff_id.div_const _)
  have hflat : ∀ t, 0 ≤ t → t < v/2 → R t = 1 := by
    intro t _ ht
    exact χ.one _ ((div_le_iff₀ hv).mpr (by linarith))
  have hrad := CompactPass.smooth_norm_flat (E := Amb n) hR (by positivity : 0 < v/2) hflat
  have hFns : ContDiffOn ℝ (⊤ : ℕ∞) F O := by
    intro z hz
    have hhat : ContDiffAt ℝ (⊤ : ℕ∞) (hat (n := n)) z.1 := CompactPass.hat_at hz
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Amb n × Amb n => hat z.1) z :=
      hhat.comp (f := Prod.fst) z contDiffAt_fst
    exact (hrad.contDiffAt.comp z (h1.sub contDiffAt_snd)).contDiffWithinAt
  have hcomp : IsCompact A := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hfd := (hFns.continuousOn_fderiv_of_isOpen hO (by simp)).mono hAO
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hfd
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro q S d hd
  let z : Amb n × Amb n := (q,S)
  have hz : z ∈ A := ⟨q.property, S.property⟩
  let L : Amb n →L[ℝ] (Amb n × Amb n) := (ContinuousLinearMap.id ℝ _).prod 0
  have hL : HasFDerivAt (fun a : Amb n => (a, (S : Amb n))) L (q : Amb n) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hFz := (hFns.contDiffAt (hO.mem_nhds (hAO hz))).differentiableAt (by simp)
  have he := hFz.hasFDerivAt.comp (q : Amb n) hL
  change |fderiv ℝ (F ∘ fun a : Amb n => (a,(S : Amb n))) q d| ≤ _
  rw [he.fderiv, ContinuousLinearMap.comp_apply]
  refine ((fderiv ℝ F z).le_opNorm (L d)).trans ?_
  have hLd : ‖L d‖ ≤ 1 := by
    change ‖(d,(0 : Amb n))‖ ≤ 1
    rwa [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact (mul_le_mul ((hC z hz).trans (le_max_right _ _)) hLd (norm_nonneg _)
    (zero_le_one.trans (le_max_left 1 C))).trans_eq (mul_one _)

/-- The empty-history cutoff has bounded first jets inside the cutoff region,
and its first jets vanish at every site outside that region. -/
theorem empty_cut_jet_bound (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) [LinearOrder g.TestLabel]
      (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y)
      (q S : Config g.X 3) (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
      |jet (fun u => DelJointCut p F S χ v (u,Hist.empty)) q ![x] ![w]| ≤
        if g.index x ∈ F then C else 0 := by
  obtain ⟨C, hC, hsite⟩ := site_cut_derivative_bound 3 χ hv
  refine ⟨C, hC, ?_⟩
  intro g _ p F q S x w hw
  let I := Finset.univ.filter (fun y : g.X => g.index y ∈ F)
  let a (y : g.X) (z : Amb 3) := χ.f (‖hat z - (S y : Amb 3)‖ / v)
  let c := fun y => (q y : Amb 3)
  have hdiff (y : g.X) (_ : y ∈ I) : DifferentiableAt ℝ (a y) (c y) := by
    let R : ℝ → ℝ := fun t => χ.f (t / v)
    have hR : ContDiff ℝ (⊤ : ℕ∞) R := χ.smooth.comp (contDiff_id.div_const _)
    have hflat : ∀ t, 0 ≤ t → t < v/2 → R t = 1 := by
      intro t _ ht
      exact χ.one _ ((div_le_iff₀ hv).mpr (by linarith))
    have hrad := CompactPass.smooth_norm_flat (E := Amb 3) hR (by positivity : 0 < v/2) hflat
    have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Amb 3 => hat z - (S y : Amb 3)) (c y) :=
      (CompactPass.hat_at (CompactLocalCentres.spin_ne_zero (q y))).sub contDiffAt_const
    have hh := hrad.contDiffAt.comp (f := fun z : Amb 3 => hat z - (S y : Amb 3)) (c y) hn
    exact hh.differentiableAt (by simp)
  have he : normalizedExtension (fun u => DelJointCut p F S χ v (u,Hist.empty)) =ᶠ[𝓝 c]
      (fun u => ∏ y ∈ I, a y (u y)) := by
    filter_upwards [CompactPass.nonzero_nhds (w := c)
      (fun y => CompactLocalCentres.spin_ne_zero (q y))] with u hu
    unfold normalizedExtension
    rw [dite_eq_left hu]
    have hl : memberList (Hist.empty : p.Collection) = [] := by
      have hm : members (Hist.empty : p.Collection) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ => by simp [Hist.empty]
      rw [memberList, hm]
      simp
    unfold DelJointCut
    simp only [hl, List.not_mem_nil, false_implies, implies_true, ite_true]
    rfl
  unfold jet
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change |fderiv ℝ (normalizedExtension
    (fun u => DelJointCut p F S χ v (u,Hist.empty))) c (Pi.single x w)| ≤ _
  rw [he.fderiv_eq]
  have h := coordinate_product_derivative I a c x w hdiff
    (fun y _ => χ.bounds _) (fun _ => hsite (q x) (S x) w hw)
  simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using h

end SigmaModel.DelReverseResidualBias
