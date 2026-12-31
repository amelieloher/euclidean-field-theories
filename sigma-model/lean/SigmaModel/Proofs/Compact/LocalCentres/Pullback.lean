module

public import SigmaModel.Statements.Compact.Centres
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Retraction of local centres (P2:L1080)

Pulling a function on configurations back along a map of sites gives a sum of
jets over the fibres of the map.
-/

public section

open SigmaModel.Compact
open Filter Set
open scoped Topology

namespace SigmaModel.CompactLocalCentres

variable {n : ℕ}

theorem spin_ne_zero (q : Sph n) : (q : Amb n) ≠ 0 := by
  have h := q.property
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact norm_ne_zero_iff.mp (by rw [h]; norm_num)

theorem unitSpin_coe (q : Sph n) (h : (q : Amb n) ≠ 0) :
    unitSpin (q : Amb n) h = q := by
  apply Subtype.ext
  have hq := q.property
  rw [Metric.mem_sphere, dist_zero_right] at hq
  simp [unitSpin, hat, hq]

theorem normalizedExtension_coe {X E : Type*} [Zero E]
    (U : Config X n → E) (q : Config X n) :
    normalizedExtension U (fun x => (q x : Amb n)) = U q := by
  rw [normalizedExtension, dite_eq_left (fun x => spin_ne_zero (q x))]
  congr 1
  funext x
  exact unitSpin_coe _ _

theorem ambientChart_coe {X : Type*} (D : Set (Config X n))
    (q : Config X n) (hq : q ∈ D) :
    (fun x => (q x : Amb n)) ∈ ambientChart D := by
  refine ⟨fun x => spin_ne_zero (q x), ?_⟩
  convert hq using 1
  funext x
  exact unitSpin_coe _ _

theorem isOpen_ambientChart {X : Type*} [Fintype X] (D : Set (Config X n))
    (hD : IsOpen D) : IsOpen (ambientChart D) := by
  classical
  let A : Set (X → Amb n) := {v | ∀ i, v i ≠ 0}
  have hA : IsOpen A := by
    have heq : A = ⋂ i : X, (fun v : X → Amb n => v i) ⁻¹' {0}ᶜ := by
      ext v
      simp [A]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i =>
      isClosed_singleton.isOpen_compl.preimage (continuous_apply i))
  let f : A → Config X n := fun v i => unitSpin (v.val i) (v.property i)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    change Continuous (fun v : A => hat (v.val i))
    unfold hat
    have h : Continuous (fun v : A => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (h.norm.inv₀ (fun v => norm_ne_zero_iff.mpr (v.property i))).smul h
  have hpre : IsOpen (f ⁻¹' D) := hf.isOpen_preimage _ hD
  have hopen := hA.isOpenMap_subtype_val _ hpre
  convert hopen using 1
  ext v
  constructor
  · rintro ⟨hv, hD⟩
    exact ⟨⟨v, hv⟩, hD, rfl⟩
  · rintro ⟨⟨v, hv⟩, hD, rfl⟩
    exact ⟨hv, hD⟩

theorem isOpen_chart {R : ℕ} [NeZero R] (τ : ℝ) :
    IsOpen (chart (n := n) (R := R) τ) := by
  have heq : chart (n := n) (R := R) τ =
      ⋂ e : Bond R, {q : Config (Site R R) n | chord q e < τ} := by
    ext q
    simp [chart]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro e
  apply isOpen_lt _ continuous_const
  unfold chord
  fun_prop

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear pullback of ambient fields. -/
@[expose] def readSites (f : Y → X) : (X → Amb n) →L[ℝ] (Y → Amb n) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (f y)

omit [Fintype X] [Fintype Y] in
@[simp] theorem readSites_apply (f : Y → X) (v : X → Amb n) (y : Y) :
    readSites f v y = v (f y) := by simp [readSites]

omit [Fintype X] [Fintype Y] [NormedSpace ℝ E] in
theorem normalizedExtension_pullback (f : Y → X) (U : Config Y n → E)
    (v : X → Amb n) (hv : ∀ x, v x ≠ 0) :
    normalizedExtension (fun q : Config X n => U (q ∘ f)) v =
      normalizedExtension U (readSites f v) := by
  have h : ∀ y, readSites f v y ≠ 0 := fun y => by simpa using hv (f y)
  rw [normalizedExtension, normalizedExtension, dite_eq_left hv, dite_eq_left h]
  congr 1


private theorem nonzero_eventually (q : Config X n) :
    ∀ᶠ v : X → Amb n in 𝓝 (fun x => (q x : Amb n)), ∀ x, v x ≠ 0 := by
  apply Filter.eventually_all.mpr
  intro x
  exact ((isClosed_singleton.isOpen_compl.preimage (continuous_apply x)).mem_nhds
    (show (fun z => (q z : Amb n)) ∈ (fun v : X → Amb n => v x) ⁻¹' {0}ᶜ
      from spin_ne_zero (q x)))

variable [DecidableEq X] [DecidableEq Y]

theorem jet_pullback (f : Y → X) (U : Config Y n → E)
    (D : Set (Config Y n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (q : Config X n) (hq : q ∘ f ∈ D) {m : ℕ}
    (I : Fin m → X) (v : Fin m → Amb n) :
    jet (fun q : Config X n => U (q ∘ f)) q I v =
      ∑ J ∈ Fintype.piFinset (fun j => Finset.univ.filter (fun y => f y = I j)),
        jet U (q ∘ f) J v := by
  classical
  let A : (X → Amb n) →L[ℝ] (Y → Amb n) := readSites f
  let a : X → Amb n := fun x => (q x : Amb n)
  let F := normalizedExtension U
  let D' := ambientChart D
  have ho : IsOpen D' := isOpen_ambientChart D hD
  have ha : A a ∈ D' := ambientChart_coe D (q ∘ f) hq
  have he : normalizedExtension (fun q : Config X n => U (q ∘ f)) =ᶠ[𝓝 a] F ∘ A :=
    (nonzero_eventually q).mono fun w hw => normalizedExtension_pullback f U w hw
  have hcomp := A.iteratedFDerivWithin_comp_right hU ho.uniqueDiffOn
    (ho.preimage A.continuous).uniqueDiffOn ha (i := m) (by simp)
  rw [iteratedFDerivWithin_of_isOpen m (ho.preimage A.continuous) ha,
    iteratedFDerivWithin_of_isOpen m ho ha] at hcomp
  unfold jet
  change iteratedFDeriv ℝ m
    (normalizedExtension (fun q : Config X n => U (q ∘ f))) a _ = _
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, hcomp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hsingle (j : Fin m) :
      A (Pi.single (I j) (v j)) =
        ∑ y ∈ Finset.univ.filter (fun y => f y = I j), Pi.single y (v j) := by
    ext y
    simp only [A, readSites_apply, Finset.sum_apply, Finset.sum_pi_single]
    by_cases hy : f y = I j
    · simp [hy, Pi.single_eq_same]
    · simp [hy]
  simp only [hsingle, ContinuousMultilinearMap.map_sum_finset]
  rfl

/-- Product weights bound the sum of jets on the fibres of a site map. -/
theorem jet_pullback_product (f : Y → X) (U : Config Y n → E)
    (D : Set (Config Y n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (q : Config X n) (hq : q ∘ f ∈ D) {m : ℕ}
    (I : Fin m → X) (v : Fin m → Amb n) (C : ℝ) (W : Y → ℝ)
    (h : ∀ J : Fin m → Y, (∀ j, f (J j) = I j) →
      ‖jet U (q ∘ f) J v‖ ≤ C * ∏ j, W (J j)) :
    ‖jet (fun q : Config X n => U (q ∘ f)) q I v‖ ≤
      C * ∏ j, ∑ y ∈ Finset.univ.filter (fun y => f y = I j), W y := by
  rw [jet_pullback f U D hD hU q hq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ J ∈ Fintype.piFinset (fun j => Finset.univ.filter (fun y => f y = I j)),
          C * ∏ j, W (J j) := by
      apply Finset.sum_le_sum
      intro J hJ
      apply h
      intro j
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hJ j)).2
    _ = _ := by rw [← Finset.mul_sum, Finset.prod_univ_sum]

end SigmaModel.CompactLocalCentres

