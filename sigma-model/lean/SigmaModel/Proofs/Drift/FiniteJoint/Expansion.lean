module

public import SigmaModel.Proofs.Drift.FiniteJoint.PhaseValue
public import SigmaModel.Proofs.Drift.FiniteJoint.Cutoffs
public import SigmaModel.Proofs.Drift.FiniteJoint.Laplace
import SigmaModel.Proofs.Drift.FiniteJoint.JointMeasure
import SigmaModel.Proofs.Drift.FiniteJoint.LocalChart
import SigmaModel.Proofs.Drift.FiniteJoint.SpinWeight
import SigmaModel.Proofs.Drift.TorusIntegrals.Coercivity
import SigmaModel.Proofs.Drift.TorusIntegrals.Laplace
import all SigmaModel.Proofs.Drift.Finite.PartitionGaussian

/-!
# Expansion of the localized joint integral for DriftFiniteJointLaplace,
L2217–2218 and L2472–2475.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped Matrix Topology

namespace SigmaModel.DriftFiniteJoint

open DriftTorus DriftMeanCoordinates

noncomputable section

private def clippedDirection {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (q : X → Amb n) (y : Y) : Amb n :=
  (max (1/2) ‖jointMean Q q y‖)⁻¹ • jointMean Q q y

private theorem clippedDirection_continuous {X Y : Type} [Fintype X] {n : ℕ}
    (Q : Matrix Y X ℝ) (y : Y) :
    Continuous (fun q : X → Amb n => clippedDirection Q q y) := by
  have hm : Continuous (fun q : X → Amb n => jointMean Q q y) := by
    unfold jointMean
    fun_prop
  exact ((continuous_const.max hm.norm).inv₀ (fun q =>
    (lt_of_lt_of_le (by norm_num : 0 < (1/2 : ℝ)) (le_max_left _ _)).ne')).smul hm

private def clippedDiscrepancy {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (q : X → Amb n) (v : Y → Amb n) : ℝ :=
  (∑ y, ‖v y - clippedDirection Q q y‖ ^ 2) / 2

private theorem clippedDiscrepancy_continuous {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) :
    Continuous (fun z : (X → Amb n) × (Y → Amb n) => clippedDiscrepancy Q z.1 z.2) := by
  unfold clippedDiscrepancy
  apply Continuous.div_const
  apply continuous_finsetSum
  intro y _
  exact (((continuous_apply y).comp continuous_snd).sub
    ((clippedDirection_continuous Q y).comp continuous_fst)).norm.pow 2

private theorem clippedDiscrepancy_eq {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (Q : Matrix Y X ℝ) (i : X) (q : X → Amb n) (v : Y → Amb n)
    (h : ∀ y, 3 / 4 ≤ ‖jointMean Q q y‖) :
    clippedDiscrepancy Q q v = jointDiscrepancy Q i q v := by
  have hne (y : Y) : jointMean Q q y ≠ 0 := by
    intro he
    have hh := h y
    rw [he, norm_zero] at hh
    norm_num at hh
  unfold clippedDiscrepancy jointDiscrepancy clippedDirection jointDirection
  have hm (y : Y) : max (1/2 : ℝ) ‖jointMean Q q y‖ = ‖jointMean Q q y‖ :=
    max_eq_right ((by norm_num : (1/2 : ℝ) ≤ 3/4).trans (h y))
  simp only [hne, ite_false, hm]

private theorem joint_localized_data {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y]
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (Q : Matrix Y (Site s s) ℝ)
    (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y)
    {χ : Config (Site s s) (d+1) → ℝ}
    (f₀ : (Site s s → Amb (d+1)) → ℝ) (hf₀ : Continuous f₀)
    (hfχ : ∀ q, χ q = f₀ (fun x => (q x : Amb (d+1))))
    {δ t : ℝ} (hδ : 0 < δ) (hδ16 : δ ≤ 1/16) :
    let P := Periods.square s s
    let U := driftFormalEnergy (n := d+1) P Finset.univ κ a
    let o : Site s s ⊕ Y := .inr j
    let f := fun q : Site s s ⊕ Y → Amb (d+1) => f₀ (fun x => q (.inl x))
    let W := fun q : Config (Site s s ⊕ Y) (d+1) =>
      driftPartitionWeight U χ t (fun x => q (.inl x)) *
        Real.exp (-jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1))) / t)
    let G := fun q : Site s s ⊕ Y → Amb (d+1) =>
      f q * localCutoff o δ q *
        Real.exp (-(ambientEnergy P Finset.univ κ a t (fun x => q (.inl x)) +
          clippedDiscrepancy Q (fun x => q (.inl x)) (fun y => q (.inr y))) / t)
    Continuous G ∧ (∀ q, localCutoff o δ q = 0 → G q = 0) ∧
      ∀ q : Config (Site s s ⊕ Y) (d+1),
        G (fun x => (q x : Amb (d+1))) = W q * localCutoff o δ (fun x => (q x : Amb (d+1))) := by
  intro P U o f W G
  have hf : Continuous f := hf₀.comp (by fun_prop)
  have hGc : Continuous G := by
    unfold G
    let qfine (q : Site s s ⊕ Y → Amb (d+1)) : Site s s → Amb (d+1) :=
      fun x => q (.inl x)
    let qcoarse (q : Site s s ⊕ Y → Amb (d+1)) : Y → Amb (d+1) :=
      fun y => q (.inr y)
    have hqfine : Continuous qfine :=
      continuous_pi fun x => continuous_apply (Sum.inl x : Site s s ⊕ Y)
    have hqcoarse : Continuous qcoarse :=
      continuous_pi fun y => continuous_apply (Sum.inr y : Site s s ⊕ Y)
    have hU := (continuous_ambientEnergy P Finset.univ κ a (n := d+1) t).comp hqfine
    have hD := (clippedDiscrepancy_continuous Q (n := d+1)).comp (hqfine.prodMk hqcoarse)
    exact (hf.mul (localCutoff_smooth o δ).continuous).mul
      (((hU.add hD).neg.div_const t).rexp)
  have hGz (q : Site s s ⊕ Y → Amb (d+1)) (hq : localCutoff o δ q = 0) : G q = 0 := by
    simp [G, hq]
  have hGW (q : Config (Site s s ⊕ Y) (d+1)) :
      G (fun x => (q x : Amb (d+1))) = W q * localCutoff o δ (fun x => (q x : Amb (d+1))) := by
    by_cases h : localCutoff o δ (fun x => (q x : Amb (d+1))) = 0
    · simp [G,h]
    have hsmall := (pinned_lt_of_localCutoff_ne_zero o hδ _ h).le.trans hδ16
    have hm := jointMean_norm_ge Q hQ hQ₀ q j hsmall
    have hD := clippedDiscrepancy_eq Q i (fun x => (q (.inl x) : Amb (d+1)))
      (fun y => (q (.inr y) : Amb (d+1))) hm
    have hU := ambientEnergy_eq P Finset.univ κ a ha (fun x => q (.inl x)) t
    unfold G W f driftPartitionWeight
    rw [← hfχ, hU, hD]
    rw [show -(U (fun x => q (.inl x)) t +
        jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1)))) / t =
        -U (fun x => q (.inl x)) t / t -
        jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1))) / t by ring,
      sub_eq_add_neg, Real.exp_add]
    ring
  exact ⟨hGc,hGz,hGW⟩

private theorem joint_local_chart {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y]
    [DecidableEq Y] {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y)
    {χ : Config (Site s s) (d+1) → ℝ}
    (f₀ : (Site s s → Amb (d+1)) → ℝ) (hf₀ : Continuous f₀)
    (hfχ : ∀ q, χ q = f₀ (fun x => (q x : Amb (d+1))))
    {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/64) (ht : 0 < t) :
    let P := Periods.square s s
    let E := JointField (Site s s) Y j d
    let phase := jointPhase (o := j) (d := d) P κ a Q
    let o : Site s s ⊕ Y := .inr j
    let e := pole d
    let f := fun q : Site s s ⊕ Y → Amb (d+1) => f₀ (fun x => q (.inl x))
    let Cχ := jointCutoff o e f δ
    let l := (Module.finrank ℝ E : ℝ) / 2
    let M := chartMass (FreeSites o) (d+1)
    let zfun := fun t => M * ∫ z : E, Cχ t z * Real.exp (scaledExponent phase t z)
    let G := fun q : Site s s ⊕ Y → Amb (d+1) =>
      f q * localCutoff o δ q *
        Real.exp (-(ambientEnergy P Finset.univ κ a t (fun x => q (.inl x)) +
          clippedDiscrepancy Q (fun x => q (.inl x)) (fun y => q (.inr y))) / t)
    (∫ q, G (fun x => (insertPin o e q x : Amb (d+1)))
      ∂productUnif (FreeSites o) (d+1)) = t ^ l * zfun t := by
  intro P E phase o e f Cχ l M zfun G
  classical
  have hδ16 : δ ≤ 1/16 := hδ'.trans (by norm_num)
  obtain ⟨hGc,hGz,_⟩ := joint_localized_data (κ := κ) ha Q hQ hQ₀ i j f₀ hf₀ hfχ (t := t) hδ hδ16
  let μ := productUnif (FreeSites o) (d+1)
  let G' (q : Config (FreeSites o) (d+1)) := G (fun x => (insertPin o e q x : Amb (d+1)))
  have hloc := localized_graph_integral o e (by omega : 0 < d+1) G hGc hδ hδ16 ht hGz
  have hgEq : (∫ q, G' q ∂μ) = t ^ l * zfun t := by
    rw [show (∫ q, G' q ∂μ) = _ from hloc]
    unfold zfun
    congr 2
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    let w := √t • z
    by_cases h : Cχ t z = 0
    · have h' : f (pinnedGraph o e w) * localCutoff o δ (pinnedGraph o e w) = 0 := h
      simp [h, G, w, h']
    have hs := jointCutoff_small o e f z hδ ht h
    have hwq : ‖w‖^2 = t * ‖z‖^2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
    have hw : ‖w‖ ≤ 1 := by nlinarith only [hwq, hs, hδ', norm_nonneg w]
    have hD := pinned_lt_of_localCutoff_ne_zero o hδ (pinnedGraph o e w)
      (fun he => h (by simp [Cχ, jointCutoff, w, he]))
    let q := pinnedGraphSpin o e w hw
    have hm := jointMean_norm_ge Q hQ hQ₀ q j
      (hD.le.trans (hδ'.trans (by norm_num : (1/64:ℝ) ≤ 1/16)))
    have hD' := clippedDiscrepancy_eq Q i (fun x => (q (.inl x) : Amb (d+1)))
      (fun y => (q (.inr y) : Amb (d+1))) hm
    have hU := ambientEnergy_eq P Finset.univ κ a ha (fun x => q (.inl x)) t
    dsimp only
    rw [jointArea_density z ht (hs.trans_le (hδ'.trans (by norm_num))),
      jointPhase_value hκ ha Q hQ hQ₀ i j z ht hw (hD.trans_le hδ')]
    unfold G Cχ jointCutoff
    change _ * (f (fun x => (q x : Amb (d+1))) * _ *
      Real.exp (-(ambientEnergy P Finset.univ κ a t (fun x => (q (.inl x) : Amb (d+1))) +
        clippedDiscrepancy Q (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1)))) / t)) = _
    rw [hU, hD']
    let u := driftFormalEnergy P Finset.univ κ a (fun x => q (.inl x)) t
    let v := jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
      (fun y => (q (.inr y) : Amb (d+1)))
    let A := scaledArea (fineTangent z) t
    let B := scaledArea (coarseTangent z) t
    let k := f (pinnedGraph o e w) * localCutoff o δ (pinnedGraph o e w)
    change Real.exp (A+B) * (k * Real.exp (-(u+v)/t)) =
      k * Real.exp (-(u+v)/t+A+B)
    simp only [Real.exp_add]
    ring
  exact hgEq

private theorem joint_tail_point {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y]
    {κ : Lattice → ℝ} {a : PolyCoef} (Q : Matrix Y (Site s s) ℝ) (i : Site s s) (j : Y)
    {χ : Config (Site s s) (d+1) → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) Finset.univ κ a) χ)
    {c δ t : ℝ} (hc : 0 < c) (hδ : 0 < δ) (ht : 0 < t)
    (v : Config (Site s s ⊕ Y) (d+1))
    (hen : χ (fun x => v (.inl x)) ≠ 0 →
      c * pinnedSq (.inr j) (fun x => (v x : Amb (d+1))) ≤
        driftFormalEnergy (Periods.square s s) Finset.univ κ a (fun x => v (.inl x)) t +
        jointDiscrepancy Q i (fun x => (v (.inl x) : Amb (d+1)))
          (fun y => (v (.inr y) : Amb (d+1)))) :
    let U := driftFormalEnergy (n := d+1) (Periods.square s s) Finset.univ κ a
    let o : Site s s ⊕ Y := .inr j
    let W := driftPartitionWeight U χ t (fun x => v (.inl x)) *
      Real.exp (-jointDiscrepancy Q i (fun x => (v (.inl x) : Amb (d+1)))
        (fun y => (v (.inr y) : Amb (d+1))) / t)
    |W - W * localCutoff o δ (fun x => (v x : Amb (d+1)))| ≤
      Real.exp (-(c*δ/2)/t) := by
  intro U o W
  rw [← mul_one_sub, abs_mul]
  have hk := localCutoff_mem o δ (fun x => (v x : Amb (d+1)))
  by_cases h : localCutoff o δ (fun x => (v x : Amb (d+1))) = 1
  · simp [h, Real.exp_nonneg]
  by_cases hχ0 : χ (fun x => v (.inl x)) = 0
  · simp [W, driftPartitionWeight, hχ0, Real.exp_nonneg]
  have hgap : δ/2 < pinnedSq o (fun x => (v x : Amb (d+1))) := by
    by_contra! h'
    exact h (localCutoff_one o hδ _ h')
  have hen := hen hχ0
  have hexp : -U (fun x => v (.inl x)) t / t -
      jointDiscrepancy Q i (fun x => (v (.inl x) : Amb (d+1)))
        (fun y => (v (.inr y) : Amb (d+1))) / t ≤ -(c*δ/2)/t := by
    apply (le_div_iff₀ ht).mpr
    field_simp [ht.ne']
    nlinarith only [hen, mul_le_mul_of_nonneg_left hgap.le hc.le]
  have hwbound : |W| ≤ Real.exp (-(c*δ/2)/t) := by
    change |χ (fun x => v (.inl x)) * Real.exp (-U (fun x => v (.inl x)) t / t) *
      Real.exp (-jointDiscrepancy Q i (fun x => (v (.inl x) : Amb (d+1)))
        (fun y => (v (.inr y) : Amb (d+1))) / t)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ.2.1 _).1, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (hχ.2.1 _).2).trans
      (Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg, neg_div] using hexp))
  have hcut : |1 - localCutoff o δ (fun x => (v x : Amb (d+1)))| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hk.2)]
    linarith only [hk.1]
  exact (mul_le_of_le_one_right (abs_nonneg W) hcut).trans hwbound

private theorem joint_integral_tail {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y]
    [DecidableEq Y] {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y)
    {χ : Config (Site s s) (d+1) → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) Finset.univ κ a) χ)
    (f₀ : (Site s s → Amb (d+1)) → ℝ) (hf₀ : Continuous f₀)
    (hfχ : ∀ q, χ q = f₀ (fun x => (q x : Amb (d+1))))
    {c τ δ t : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/64)
    (ht : 0 < t) (htt : t < τ)
    (hco : ∀ t, 0 < t → t < τ → ∀ q : Config (Site s s ⊕ Y) (d+1),
      χ (fun x => q (.inl x)) ≠ 0 →
      c * pinnedSq (.inr j) (fun x => (q x : Amb (d+1))) ≤
        driftFormalEnergy (Periods.square s s) Finset.univ κ a (fun x => q (.inl x)) t +
        jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1)))) :
    let P := Periods.square s s
    let U := driftFormalEnergy (n := d+1) P Finset.univ κ a
    let E := JointField (Site s s) Y j d
    let phase := jointPhase (o := j) (d := d) P κ a Q
    let o : Site s s ⊕ Y := .inr j
    let e := pole d
    let f := fun q : Site s s ⊕ Y → Amb (d+1) => f₀ (fun x => q (.inl x))
    let Cχ := jointCutoff o e f δ
    let l := (Module.finrank ℝ E : ℝ) / 2
    let M := chartMass (FreeSites o) (d+1)
    let zfun := fun t => M * ∫ z : E, Cχ t z * Real.exp (scaledExponent phase t z)
    |driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y -
      t ^ l * zfun t| ≤ Real.exp (-(c*δ/2)/t) := by
  intro P U E phase o e f Cχ l M zfun
  classical
  have hf : Continuous f := hf₀.comp (by fun_prop)
  have hδ16 : δ ≤ 1/16 := hδ'.trans (by norm_num)
  have hχw : Continuous (driftPartitionWeight U χ t) := by
    have hχc : Continuous χ := by
      rw [show χ = fun q => f₀ (fun x => (q x : Amb (d+1))) from funext hfχ]
      exact hf₀.comp (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x))
    unfold driftPartitionWeight
    exact hχc.mul (((continuous_energy P Finset.univ κ a ha t).neg.div_const t).rexp)
  let W (q : Config (Site s s ⊕ Y) (d+1)) :=
    driftPartitionWeight U χ t (fun x => q (.inl x)) *
      Real.exp (-jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
        (fun y => (q (.inr y) : Amb (d+1))) / t)
  let := isProbabilityMeasure_sphUnif (n := d+1) (by omega)
  let : IsProbabilityMeasure (productUnif (Site s s) (d+1)) := by unfold productUnif; infer_instance
  have hInt := hχw.integrable_of_hasCompactSupport (μ := productUnif (Site s s) (d+1))
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨hWm,hWi,hWe⟩ := jointWeight_integral Q i U χ t ht hχw.measurable hInt
  change Measurable W at hWm
  change Integrable W _ at hWi
  change (∫ q, W q ∂productUnif (Site s s ⊕ Y) (d+1)) = _ at hWe
  have hrot (g : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (q : Config (Site s s ⊕ Y) (d+1)) :
      W (rotConfig g q) = W q := by
    unfold W driftPartitionWeight
    simp only [rotConfig, rotSpin]
    rw [jointDiscrepancy_rotate]
    have hc := hχ.2.2.1 g (fun x => q (.inl x))
    have hu := energy_rotate P Finset.univ κ a ha g (fun x => q (.inl x)) t
    unfold U
    change χ (rotConfig g (fun x => q (.inl x))) *
      Real.exp (-driftFormalEnergy P Finset.univ κ a
        (rotConfig g (fun x => q (.inl x))) t / t) * _ = _
    rw [hc,hu]
  rw [integral_pin_measurable (by omega : 0 < d+1) o e hWm hWi hrot] at hWe
  let G (q : Site s s ⊕ Y → Amb (d+1)) :=
    f q * localCutoff o δ q *
      Real.exp (-(ambientEnergy P Finset.univ κ a t (fun x => q (.inl x)) +
        clippedDiscrepancy Q (fun x => q (.inl x)) (fun y => q (.inr y))) / t)
  obtain ⟨hGc,hGz,hGW⟩ :=
    joint_localized_data (κ := κ) ha Q hQ hQ₀ i j f₀ hf₀ hfχ (t := t) hδ hδ16
  let μ := productUnif (FreeSites o) (d+1)
  let : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let W' (q : Config (FreeSites o) (d+1)) := W (insertPin o e q)
  let G' (q : Config (FreeSites o) (d+1)) := G (fun x => (insertPin o e q x : Amb (d+1)))
  have hW'i : Integrable W' μ := by
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hχw.continuousOn
    apply (integrable_const K).mono'
      ((hWm.comp (continuous_insertPin o e).measurable).aestronglyMeasurable)
    refine ae_of_all _ fun q => ?_
    change ‖W (insertPin o e q)‖ ≤ K
    unfold W
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hb := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (jointDiscrepancy_nonneg Q i
        (fun x => (insertPin o e q (.inl x) : Amb (d+1)))
        (fun y => (insertPin o e q (.inr y) : Amb (d+1))))) ht.le)
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hK _ (by simp))
  have hG'i : Integrable G' μ :=
    (hGc.comp (continuous_pi fun x => continuous_subtype_val.comp
      ((continuous_apply x).comp (continuous_insertPin o e)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hdiff : ∀ q, |W' q - G' q| ≤ Real.exp (-(c*δ/2)/t) := by
    intro q
    let v := insertPin o e q
    have hEq := hGW v
    change G' q = W' q * localCutoff o δ (fun x => (v x : Amb (d+1))) at hEq
    rw [hEq]
    exact joint_tail_point Q i j hχ hc hδ ht v (hco t ht htt v)
  have hgEq : (∫ q, G' q ∂μ) = t ^ l * zfun t :=
    joint_local_chart hκ ha Q hQ hQ₀ i j f₀ hf₀ hfχ hδ hδ' ht
  rw [← hWe, ← hgEq, ← integral_sub hW'i hG'i]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hW'i.sub hG'i).abs (integrable_const _)
      (ae_of_all _ hdiff)).trans_eq (by simp))

private theorem joint_bound {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y]
    [DecidableEq Y] {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y)
    {χ : Config (Site s s) (d+1) → ℝ}
    (f₀ : (Site s s → Amb (d+1)) → ℝ)
    (hfχ : ∀ q, χ q = f₀ (fun x => (q x : Amb (d+1))))
    {c τ δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ64 : δ ≤ 1/64)
    (hco : ∀ t, 0 < t → t < τ → ∀ q : Config (Site s s ⊕ Y) (d+1),
      χ (fun x => q (.inl x)) ≠ 0 →
      c * pinnedSq (.inr j) (fun x => (q x : Amb (d+1))) ≤
        driftFormalEnergy (Periods.square s s) Finset.univ κ a (fun x => q (.inl x)) t +
        jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1)))) :
    let P := Periods.square s s
    let E := JointField (Site s s) Y j d
    let phase := jointPhase (o := j) (d := d) P κ a Q
    let o : Site s s ⊕ Y := .inr j
    let e := pole d
    let f := fun q : Site s s ⊕ Y → Amb (d+1) => f₀ (fun x => q (.inl x))
    let Cχ := jointCutoff o e f δ
    let N : ℝ := Fintype.card (Site s s) + Fintype.card Y
    let t₀ := min τ (min δ (c / (2*(N+1))))
    ∀ t, 0 < t → t < t₀ → ∀ z : E, Cχ t z ≠ 0 →
      t * laplaceScale z ^ 2 ≤ 1/4 ∧ scaledExponent phase t z ≤ -(c/2 * ‖z‖ ^ 2) := by
  intro P E phase o e f Cχ N t₀ t ht htt z hz
  classical
  have hsmall := jointCutoff_small o e f z hδ ht hz
  have httδ : t ≤ δ := htt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlarge : t * laplaceScale z ^ 2 ≤ 1/4 := by
    unfold laplaceScale
    nlinarith only [hsmall, httδ, hδ64,
      mul_nonneg ht.le (sq_nonneg (‖z‖-1))]
  refine ⟨hlarge, ?_⟩
  let w := √t • z
  have hwq : ‖w‖ ^ 2 = t * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  have hw : ‖w‖ ≤ 1 := by nlinarith only [hwq, hsmall, hδ64, norm_nonneg w]
  let q := pinnedGraphSpin o e w hw
  have hD := pinned_lt_of_localCutoff_ne_zero o hδ (pinnedGraph o e w)
    (fun h => hz (by simp [Cχ, jointCutoff, w, h]))
  have hχq : χ (fun x => q (.inl x)) ≠ 0 := by
    intro he
    apply hz
    have hh := hfχ (fun x => q (.inl x))
    change χ (fun x => q (.inl x)) = f (pinnedGraph o e w) at hh
    simp [Cχ, jointCutoff, w, ← hh, he]
  have hphase := jointPhase_value hκ ha Q hQ hQ₀ i j z ht hw (hD.trans_le hδ64)
  have hcost := hco t ht (htt.trans_le (min_le_left _ _)) q hχq
  have hDnorm := graph_pinnedSq_lower o e w
  rw [hwq] at hDnorm
  have harea := jointArea_bound z ht (hsmall.trans_le (hδ64.trans (by norm_num)))
  have hcₜ : t*N ≤ c/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(N+1))).mp
      (htt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh, ht.le]
  rw [hphase]
  have hE := mul_le_mul_of_nonneg_left hDnorm hc.le
  have hmain :
      -(driftFormalEnergy P Finset.univ κ a (fun x => q (.inl x)) t +
        jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
          (fun y => (q (.inr y) : Amb (d+1)))) / t ≤ -c * ‖z‖^2 := by
    apply (div_le_iff₀ ht).mpr
    change c * pinnedSq o (pinnedGraph o e w) ≤ _ at hcost
    nlinarith only [hcost, hE]
  linarith only [hmain, harea, mul_le_mul_of_nonneg_right hcₜ (sq_nonneg ‖z‖)]

theorem joint_partition_expansion {s : ℕ} [NeZero s] {Y : Type} [Fintype Y] [DecidableEq Y]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) {d : ℕ}
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y)
    {χ : Config (Site s s) (d+1) → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) Finset.univ κ a) χ) :
    let P := Periods.square s s
    let U := driftFormalEnergy (n := d+1) P Finset.univ κ a
    let E := JointField (Site s s) Y j d
    let phase := jointPhase (o := j) (d := d) P κ a Q
    let H := fun z : E => -scaledExponent phase 0 z
    let A := fun z : E => laplaceScale z ^ 4 * iteratedDeriv 1
      (fun w => phase (laplaceBase z,w)) 0
    let B := fun z : E => laplaceScale z ^ 6 * (iteratedDeriv 2
      (fun w => phase (laplaceBase z,w)) 0 / 2)
    let p := fun z : E => Real.exp (-H z)
    let l := (Module.finrank ℝ E : ℝ) / 2
    Integrable (fun z => A z * p z) volume ∧
    Integrable (fun z => B z * p z) volume ∧
    Integrable (fun z => A z ^ 2 * p z) volume ∧
    ∃ M : ℝ, 0 < M ∧ 0 < ∫ z, p z ∧
      (fun t => (driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y) / t ^ l -
        (M * (∫ z, p z) + t * (M * ∫ z, A z * p z) +
          t ^ 2 * (M * ∫ z, (B z + A z ^ 2 / 2) * p z))) =O[𝓝[>] 0] (fun t => t ^ 3) := by
  intro P U E phase H A B p l
  classical
  let o : Site s s ⊕ Y := .inr j
  let e := pole d
  let δ : ℝ := 1/64
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ ≤ 1/16 := by norm_num [δ]
  obtain ⟨f₀, hf₀, hfχ⟩ := hχ.1
  let f (q : Site s s ⊕ Y → Amb (d+1)) := f₀ (fun x => q (.inl x))
  have hf : Continuous f := hf₀.continuous.comp (by fun_prop)
  have hf_range (q : Config (Site s s ⊕ Y) (d+1)) :
      0 ≤ f (fun x => (q x : Amb (d+1))) ∧ f (fun x => (q x : Amb (d+1))) ≤ 1 := by
    unfold f
    rw [← hfχ]
    exact hχ.2.1 _
  obtain ⟨r₀, hr₀, hχ₁⟩ := hχ.2.2.2.1
  have hf_inner (q : Config (Site s s ⊕ Y) (d+1))
      (hq : pinnedSq o (fun x => (q x : Amb (d+1))) < r₀) :
      f (fun x => (q x : Amb (d+1))) = 1 := by
    unfold f
    rw [← hfχ]
    apply hχ₁
    have h : driftAlignmentSq (fun x : Site s s => q (.inl x)) ≤
        ∑ x : Site s s, ‖(q (.inl x) : Amb (d+1)) - (q o : Amb (d+1))‖ ^ 2 := by
      unfold driftAlignmentSq
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ (q o)
    unfold pinnedSq at hq
    rw [Fintype.sum_sum_type] at hq
    have hnon : 0 ≤ ∑ y : Y, ‖(q (.inr y) : Amb (d+1)) - (q o : Amb (d+1))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h.trans_lt (by linarith)
  obtain ⟨r, hr, hinner⟩ := jointCutoff_inner o e f hr₀ hf_inner hδ hδ'
  obtain ⟨c, τ, hc, hτ, hco⟩ := joint_energy_coercivity κ a ha Q hQ hQ₀ i j hχ
  let N : ℝ := Fintype.card (Site s s) + Fintype.card Y
  let t₀ := min τ (min δ (c / (2*(N+1))))
  have ht₀ : 0 < t₀ := lt_min hτ (lt_min hδ (div_pos hc (by positivity)))
  let Cχ := jointCutoff o e f δ
  have hbound (t : ℝ) (ht : 0 < t) (htt : t < t₀) (z : E) (hz : Cχ t z ≠ 0) :
      t * laplaceScale z ^ 2 ≤ 1/4 ∧ scaledExponent phase t z ≤ -(c/2 * ‖z‖ ^ 2) :=
    joint_bound hκ ha Q hQ hQ₀ i j f₀ hfχ hc hδ (le_refl δ) hco t ht htt z hz
  have hH (z : E) : c/2 * ‖z‖ ^ 2 ≤ H z := by
    have hc' : ContinuousAt (fun t : ℝ => scaledExponent phase t z) 0 := by
      unfold scaledExponent
      exact (continuous_const.mul ((jointPhase_smooth P κ a Q).continuous.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const)))).continuousAt
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), scaledExponent phase t z ≤ -(c/2 * ‖z‖^2) := by
      have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖z‖^2 < r^2 :=
        ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
          (by simpa using sq_pos_of_pos hr)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₀, hz] with t ht ht' hz'
      have hne : Cχ t z ≠ 0 := by
        change jointCutoff o e f δ t z ≠ 0
        rw [hinner t z ht'.1 hz'.le]
        norm_num
      exact (hbound t ht'.1 ht'.2 z hne).2
    have hh := le_of_tendsto (hc'.tendsto.mono_left nhdsWithin_le_nhds) he
    change c / 2 * ‖z‖ ^ 2 ≤ -scaledExponent phase 0 z
    linarith only [hh]
  have hμ : (volume : Measure E) ≠ 0 := by
    intro hh
    exact (Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure E)) Set.univ isOpen_univ
      ⟨0, Set.mem_univ 0⟩) (by simp [hh])
  have hLap := scaled_coefficients_integrable (volume : Measure E) hμ phase
    (jointPhase_smooth P κ a Q) Cχ hr ht₀ (by norm_num : 0 < (1/4 : ℝ)) (half_pos hc)
    (gaussian_moment volume (half_pos hc) _) hH
    (fun t _ _ => (jointCutoff_continuous o e f hf δ t).measurable)
    (fun t z ht _ => ⟨(jointCutoff_range o e f hf_range hδ hδ' ht z).1,
      (jointCutoff_range o e f hf_range hδ hδ' ht z).2, hinner t z ht⟩)
    (fun t z ht htt hz => hbound t ht htt z hz)
  change Integrable (fun z => A z * p z) volume ∧
    Integrable (fun z => B z * p z) volume ∧ Integrable (fun z => A z^2 * p z) volume ∧
    0 < ∫ z, p z ∧
      (fun t => (∫ z, Cχ t z * Real.exp (scaledExponent phase t z)) -
        ((∫ z, p z) + t * (∫ z, A z * p z) + t^2 * (∫ z, (B z+A z^2/2)*p z))) =O[𝓝[>] 0]
        (fun t => t^3) at hLap
  obtain ⟨hAi, hBi, hAAi, hp, hL⟩ := hLap
  refine ⟨hAi,hBi,hAAi,chartMass (FreeSites o) (d+1),chartMass_pos _ (by omega),hp,?_⟩
  let M := chartMass (FreeSites o) (d+1)
  let zfun (t : ℝ) := M * ∫ z : E, Cχ t z * Real.exp (scaledExponent phase t z)
  have hG : (fun t => zfun t - (M * (∫ z, p z) + t*(M * ∫ z, A z*p z) +
        t^2*(M * ∫ z, (B z+A z^2/2)*p z))) =O[𝓝[>] 0] (fun t => t^3) :=
    (hL.const_mul_left M).congr_left (fun t => by unfold zfun; ring)
  have htail : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y -
        t ^ l * zfun t| ≤ Real.exp (-(c*δ/2)/t) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact joint_integral_tail hκ ha Q hQ hQ₀ i j hχ f₀ hf₀.continuous hfχ
      hc hδ (le_refl δ) ht.1 (ht.2.trans_le (min_le_left _ _)) hco
  have htail' : (fun t => driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y /
      t ^ l - zfun t) =O[𝓝[>] 0] (fun t => t ^ 3) := by
    have he : (fun t => driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y /
        t ^ l - zfun t) =O[𝓝[>] 0] (fun t => Real.exp (-(c*δ/2)/t) / t^l) := by
      apply IsBigO.of_bound 1
      filter_upwards [htail, self_mem_nhdsWithin] with t ht ht'
      have htpos : 0 < t := ht'
      have htp : 0 < t^l := Real.rpow_pos_of_pos htpos _
      rw [one_mul, show driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y /
        t ^ l - zfun t = (driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y -
          t ^ l * zfun t) / t^l by field_simp,
        Real.norm_eq_abs, abs_div, abs_of_pos htp, Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right ht htp.le
    exact he.trans (DriftFinite.exponential_scaled_tail (by positivity : 0 < c*δ/2))
  exact (htail'.add hG).congr_left (fun t => by ring)

end

end SigmaModel.DriftFiniteJoint
