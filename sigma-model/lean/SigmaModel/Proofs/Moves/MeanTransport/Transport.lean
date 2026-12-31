module

public import SigmaModel.Statements.Moves.MeanTransport
public import SigmaModel.Proofs.Moves.MeanTransport.RotationInverse
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# CompactMeanTransport (P2:L1710–1714)

The paper extends the short rotation between the mean directions `u, u'` by `exp(κ log R)`.
Here the same properties come from a construction without logarithm. Let `κ` be a smooth
cutoff, symmetric in the two means, and `e` the normalised midpoint of `u` and `u'`. Move
`e` towards `u` and towards `u'` by the amount `κ` (normalised chords) to get `a` and `b`,
and take the shortest rotation from `a` to `b`. It is the identity for `κ = 0`, equals the
shortest rotation from `u` to `u'` for `κ = 1`, and exchanging the means exchanges `a` and
`b`, so the transport back is the inverse.
-/

public section

open Filter Topology
open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.Shortest

namespace SigmaModel

namespace CompactMeanTransport

noncomputable section

variable {n : ℕ}

/-! ### Unit vectors -/

private theorem norm_hat {v : Amb n} (h : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem hat_unit {v : Amb n} (h : ‖v‖ = 1) : hat v = v := by
  simp [hat, h]

private theorem hat_map (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) : hat (g v) = g (hat v) := by
  simp [hat]

private theorem inner_hat_pos {v w : Amb n} (h : 0 < inner ℝ v w) : 0 < inner ℝ (hat w) v := by
  have hw : w ≠ 0 := by
    intro hz
    simp [hz] at h
  rw [hat, real_inner_smul_left, real_inner_comm]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw)) h

private theorem inner_hat_hat_nonneg {v w : Amb n} (h : 0 ≤ inner ℝ v w) :
    0 ≤ inner ℝ (hat v) (hat w) := by
  rw [hat, hat, real_inner_smul_left, real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h)

private theorem rotation_unit_self {a : Amb n} (h : ‖a‖ = 1) :
    shortestRotation a a = ContinuousLinearMap.id ℝ (Amb n) :=
  rotation_self (⟨a, by simpa using h⟩ : Sph n)

private theorem rotation_unit_norm {a b : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : -1 < inner ℝ a b) (v : Amb n) : ‖shortestRotation a b v‖ = ‖v‖ :=
  (ShortestRotation.proof n (⟨a, by simpa using ha⟩ : Sph n)
    (⟨b, by simpa using hb⟩ : Sph n) h).1 v

private theorem rotation_unit_apply {a b : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : -1 < inner ℝ a b) : shortestRotation a b a = b :=
  (ShortestRotation.proof n (⟨a, by simpa using ha⟩ : Sph n)
    (⟨b, by simpa using hb⟩ : Sph n) h).2.1

/-! ### The cutoff and the two arms -/

private def meanCut (m : Amb n) : ℝ :=
  Real.smoothTransition ((‖m‖ ^ 2 - 1 / 16) / (3 / 16))

private def angleCut (m m' : Amb n) : ℝ :=
  Real.smoothTransition ((1 / 4 - ‖hat m - hat m'‖ ^ 2) / (3 / 16))

private def cut (p : Amb n × Amb n) : ℝ := meanCut p.1 * meanCut p.2 * angleCut p.1 p.2

private def mid (p : Amb n × Amb n) : Amb n := hat (hat p.1 + hat p.2)

private def armLeft (p : Amb n × Amb n) : Amb n :=
  hat ((1 - cut p) • mid p + cut p • hat p.1)

private def armRight (p : Amb n × Amb n) : Amb n :=
  hat ((1 - cut p) • mid p + cut p • hat p.2)

private def transport (p : Amb n × Amb n) : Amb n →L[ℝ] Amb n :=
  if cut p = 0 then ContinuousLinearMap.id ℝ (Amb n)
  else shortestRotation (armLeft p) (armRight p)

private theorem cut_mem (p : Amb n × Amb n) : 0 ≤ cut p ∧ cut p ≤ 1 := by
  have h0 (x : ℝ) : 0 ≤ Real.smoothTransition x := Real.smoothTransition.nonneg x
  have h1 (x : ℝ) : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
  have hmul {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
    (mul_le_of_le_one_left hy0 hx).trans hy
  exact ⟨mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _),
    hmul (hmul (h1 _) (h0 _) (h1 _)) (h0 _) (h1 _)⟩

private theorem meanCut_zero {m : Amb n} (h : ‖m‖ ≤ 1 / 4) : meanCut m = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have := pow_le_pow_left₀ (norm_nonneg m) h 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

private theorem meanCut_one {m : Amb n} (h : 1 / 2 ≤ ‖m‖) : meanCut m = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := pow_le_pow_left₀ (by norm_num) h 2
  rw [le_div_iff₀ (by norm_num)]
  linarith

private theorem angleCut_zero {m m' : Amb n} (h : 1 / 2 ≤ ‖hat m - hat m'‖) :
    angleCut m m' = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have := pow_le_pow_left₀ (by norm_num) h 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

private theorem angleCut_one {m m' : Amb n} (h : ‖hat m - hat m'‖ ≤ 1 / 4) :
    angleCut m m' = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [le_div_iff₀ (by norm_num)]
  linarith

private theorem cut_swap (m m' : Amb n) : cut (m', m) = cut (m, m') := by
  simp only [cut, angleCut, norm_sub_rev (hat m') (hat m)]
  ring

private theorem mid_swap (m m' : Amb n) : mid (m', m) = mid (m, m') := by
  simp only [mid, add_comm]

private theorem armLeft_swap (m m' : Amb n) : armLeft (m', m) = armRight (m, m') := by
  simp only [armLeft, armRight, cut_swap m m', mid_swap m m']

private theorem armRight_swap (m m' : Amb n) : armRight (m', m) = armLeft (m, m') := by
  simp only [armLeft, armRight, cut_swap m m', mid_swap m m']

/-! ### The domain of the rotation formula -/

private def domain : Set (Amb n × Amb n) :=
  {p | (1 / 8 < ‖p.1‖ ∧ 1 / 8 < ‖p.2‖) ∧ ‖hat p.1 - hat p.2‖ < 1}

private theorem mem_domain_of_cut {p : Amb n × Amb n} (h : cut p ≠ 0) : p ∈ domain := by
  have h1 : meanCut p.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 : meanCut p.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h3 : angleCut p.1 p.2 ≠ 0 := right_ne_zero_of_mul h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra hc
    exact h1 (meanCut_zero (by linarith [le_of_not_gt hc]))
  · by_contra hc
    exact h2 (meanCut_zero (by linarith [le_of_not_gt hc]))
  · by_contra hc
    exact h3 (angleCut_zero (by linarith [le_of_not_gt hc]))

private theorem ne_zero_of_eighth {v : Amb n} (h : 1 / 8 < ‖v‖) : v ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) h)

/-- The data of a pair in the domain: the midpoint is a unit vector making acute angles
with both mean directions. -/
private theorem domain_facts {p : Amb n × Amb n} (hp : p ∈ domain) :
    ‖hat p.1‖ = 1 ∧ ‖hat p.2‖ = 1 ∧ 0 < inner ℝ (hat p.1) (hat p.2) ∧
      hat p.1 + hat p.2 ≠ 0 ∧ ‖mid p‖ = 1 ∧ 0 < inner ℝ (mid p) (hat p.1) ∧
      0 < inner ℝ (mid p) (hat p.2) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hu := norm_hat (ne_zero_of_eighth h1)
  have hv := norm_hat (ne_zero_of_eighth h2)
  have hc : 0 < inner ℝ (hat p.1) (hat p.2) := by
    have h := norm_sub_sq_real (hat p.1) (hat p.2)
    rw [hu, hv] at h
    have h4 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
    linarith
  have hsu : 0 < inner ℝ (hat p.1) (hat p.1 + hat p.2) := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hu]
    linarith
  have hsv : 0 < inner ℝ (hat p.2) (hat p.1 + hat p.2) := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hv, real_inner_comm]
    linarith
  have hs : hat p.1 + hat p.2 ≠ 0 := by
    intro hz
    simp [hz] at hsu
  exact ⟨hu, hv, hc, hs, norm_hat hs, inner_hat_pos hsu, inner_hat_pos hsv⟩

private theorem arm_ne_zero {p : Amb n × Amb n} {u : Amb n} (hm : ‖mid p‖ = 1)
    (hu : 0 < inner ℝ (mid p) u) : (1 - cut p) • mid p + cut p • u ≠ 0 := by
  intro hz
  have h := congrArg (inner ℝ (mid p)) hz
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hm, inner_zero_right] at h
  obtain ⟨h0, h1⟩ := cut_mem p
  rcases eq_or_lt_of_le h1 with h1 | h1
  · rw [h1] at h
    linarith
  · nlinarith [mul_nonneg h0 hu.le]

private theorem arm_facts {p : Amb n × Amb n} (hp : p ∈ domain) :
    ‖armLeft p‖ = 1 ∧ ‖armRight p‖ = 1 ∧ -1 < inner ℝ (armLeft p) (armRight p) := by
  obtain ⟨-, -, hc, -, hm, hmu, hmv⟩ := domain_facts hp
  refine ⟨norm_hat (arm_ne_zero hm hmu), norm_hat (arm_ne_zero hm hmv), ?_⟩
  refine lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) ?_
  obtain ⟨h0, h1⟩ := cut_mem p
  have h1' : 0 ≤ 1 - cut p := sub_nonneg.mpr h1
  refine inner_hat_hat_nonneg ?_
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hmm : 0 ≤ inner ℝ (mid p) (mid p) := real_inner_self_nonneg
  have hum : 0 ≤ inner ℝ (hat p.1) (mid p) := by rw [real_inner_comm]; exact hmu.le
  have h2 := hmv.le
  have h3 := hc.le
  positivity

/-- On the whole domain the transport is the rotation formula, also where `κ = 0`. -/
private theorem transport_eq {p : Amb n × Amb n} (hp : p ∈ domain) :
    transport p = shortestRotation (armLeft p) (armRight p) := by
  unfold transport
  split_ifs with h
  · obtain ⟨-, -, -, -, hm, -, -⟩ := domain_facts hp
    have ha : armLeft p = mid p := by simp [armLeft, h, hat_unit hm]
    have hb : armRight p = mid p := by simp [armRight, h, hat_unit hm]
    rw [ha, hb, rotation_unit_self hm]
  · rfl

/-! ### Smoothness -/

private theorem hat_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → Amb n} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (h : ∀ x ∈ U, f x ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => hat (f x)) U :=
  ((hf.norm ℝ h).inv fun x hx => norm_ne_zero_iff.mpr (h x hx)).smul hf

private theorem transport_smoothOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (transport (n := n)) domain := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.fst : Amb n × Amb n → Amb n) domain :=
    contDiff_fst.contDiffOn
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.snd : Amb n × Amb n → Amb n) domain :=
    contDiff_snd.contDiffOn
  have hu := hat_smooth h1 fun p hp => ne_zero_of_eighth hp.1.1
  have hv := hat_smooth h2 fun p hp => ne_zero_of_eighth hp.1.2
  have hm : ContDiffOn ℝ (⊤ : ℕ∞) (mid (n := n)) domain :=
    hat_smooth (hu.add hv) fun p hp => (domain_facts hp).2.2.2.1
  have hmean : ContDiff ℝ (⊤ : ℕ∞) (meanCut (n := n)) :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hangle : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n => angleCut p.1 p.2) domain :=
    Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiffOn_const.sub ((hu.sub hv).norm_sq ℝ)).div_const _)
  have hcut : ContDiffOn ℝ (⊤ : ℕ∞) (cut (n := n)) domain :=
    ((hmean.comp contDiff_fst).contDiffOn.mul (hmean.comp contDiff_snd).contDiffOn).mul hangle
  have hone : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n => 1 - cut p) domain :=
    contDiffOn_const.sub hcut
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (armLeft (n := n)) domain :=
    hat_smooth ((hone.smul hm).add (hcut.smul hu)) fun p hp =>
      arm_ne_zero (domain_facts hp).2.2.2.2.1 (domain_facts hp).2.2.2.2.2.1
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (armRight (n := n)) domain :=
    hat_smooth ((hone.smul hm).add (hcut.smul hv)) fun p hp =>
      arm_ne_zero (domain_facts hp).2.2.2.2.1 (domain_facts hp).2.2.2.2.2.2
  exact (rotation_contDiffOn ha hb fun p hp => (arm_facts hp).2.2).congr
    fun p hp => transport_eq hp

private def means : Set (Amb n × Amb n) := {p | 1 / 8 < ‖p.1‖ ∧ 1 / 8 < ‖p.2‖}

private theorem means_open : IsOpen (means (n := n)) :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_const continuous_snd.norm)

private theorem chord_continuousOn :
    ContinuousOn (fun p : Amb n × Amb n => ‖hat p.1 - hat p.2‖) means := by
  have h1 := hat_smooth (U := means) (contDiff_fst (𝕜 := ℝ) (E := Amb n)
    (F := Amb n)).contDiffOn fun p hp => ne_zero_of_eighth hp.1
  have h2 := hat_smooth (U := means) (contDiff_snd (𝕜 := ℝ) (E := Amb n)
    (F := Amb n)).contDiffOn fun p hp => ne_zero_of_eighth hp.2
  exact (h1.continuousOn.sub h2.continuousOn).norm

private theorem domain_open : IsOpen (domain (n := n)) :=
  chord_continuousOn.isOpen_inter_preimage means_open (isOpen_Iio (a := (1 : ℝ)))

private theorem transport_smooth : ContDiff ℝ (⊤ : ℕ∞) (transport (n := n)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ domain
  · exact transport_smoothOn.contDiffAt (domain_open.mem_nhds hp)
  let W : Set (Amb n × Amb n) := ({q | ‖q.1‖ < 1 / 4} ∪ {q | ‖q.2‖ < 1 / 4}) ∪
    (means ∩ (fun q => ‖hat q.1 - hat q.2‖) ⁻¹' Set.Ioi (1 / 2))
  have hW : IsOpen W :=
    ((isOpen_lt continuous_fst.norm continuous_const).union
      (isOpen_lt continuous_snd.norm continuous_const)).union
      (chord_continuousOn.isOpen_inter_preimage means_open isOpen_Ioi)
  have hpW : p ∈ W := by
    by_cases h1 : ‖p.1‖ < 1 / 4
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ‖p.2‖ < 1 / 4
    · exact Or.inl (Or.inr h2)
    have hm : p ∈ means := ⟨by linarith [le_of_not_gt h1], by linarith [le_of_not_gt h2]⟩
    refine Or.inr ⟨hm, ?_⟩
    have h3 : ¬ ‖hat p.1 - hat p.2‖ < 1 := fun h => hp ⟨hm, h⟩
    change 1 / 2 < ‖hat p.1 - hat p.2‖
    linarith [le_of_not_gt h3]
  have hzero : ∀ q ∈ W, cut q = 0 := by
    rintro q ((h | h) | h)
    · simp [cut, meanCut_zero (le_of_lt h)]
    · simp [cut, meanCut_zero (le_of_lt h)]
    · simp [cut, angleCut_zero (le_of_lt h.2)]
  have he : transport (n := n) =ᶠ[𝓝 p] fun _ => ContinuousLinearMap.id ℝ (Amb n) := by
    filter_upwards [hW.mem_nhds hpW] with q hq
    exact ite_eq_left (hzero q hq)
  exact contDiffAt_const.congr_of_eventuallyEq he

/-! ### The properties of the transport -/

private theorem transport_norm (p : Amb n × Amb n) (v : Amb n) : ‖transport p v‖ = ‖v‖ := by
  by_cases h : cut p = 0
  · simp [transport, h]
  obtain ⟨ha, hb, hab⟩ := arm_facts (mem_domain_of_cut h)
  rw [transport_eq (mem_domain_of_cut h)]
  exact rotation_unit_norm ha hb hab v

private theorem transport_self (m : Amb n) :
    transport (m, m) = ContinuousLinearMap.id ℝ (Amb n) := by
  by_cases h : cut (m, m) = 0
  · simp [transport, h]
  have hp := mem_domain_of_cut h
  have hu : ‖hat m‖ = 1 := (domain_facts hp).1
  have hmid : mid (m, m) = hat m := by
    have h2 : hat m + hat m = (2 : ℝ) • hat m := (two_smul ℝ _).symm
    change hat (hat m + hat m) = hat m
    rw [h2, hat, norm_smul, hu, smul_smul]
    norm_num
  have harm : (1 - cut (m, m)) • hat m + cut (m, m) • hat m = hat m := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have ha : armLeft (m, m) = hat m := by rw [armLeft, hmid, harm, hat_unit hu]
  have hb : armRight (m, m) = hat m := by rw [armRight, hmid, harm, hat_unit hu]
  rw [transport_eq hp, ha, hb, rotation_unit_self hu]

private theorem transport_back (m m' v : Amb n) :
    transport (m', m) (transport (m, m') v) = v := by
  by_cases h : cut (m, m') = 0
  · have h' : cut (m', m) = 0 := (cut_swap m m').trans h
    simp [transport, h, h']
  have h' : cut (m', m) ≠ 0 := by rwa [cut_swap]
  obtain ⟨ha, hb, hab⟩ := arm_facts (mem_domain_of_cut h)
  rw [transport_eq (mem_domain_of_cut h), transport_eq (mem_domain_of_cut h'),
    armLeft_swap m m', armRight_swap m m']
  exact rotation_inverse_apply ha hb hab v

private theorem transport_hat {m m' : Amb n} (hm : 1 / 2 ≤ ‖m‖) (hm' : 1 / 2 ≤ ‖m'‖)
    (h : ‖hat m - hat m'‖ ≤ 1 / 4) : transport (m, m') (hat m) = hat m' := by
  have hcut : cut (m, m') = 1 := by
    simp [cut, meanCut_one hm, meanCut_one hm', angleCut_one h]
  have hp : (m, m') ∈ domain := mem_domain_of_cut (by rw [hcut]; exact one_ne_zero)
  have hu : ‖hat m‖ = 1 := (domain_facts hp).1
  have hv : ‖hat m'‖ = 1 := (domain_facts hp).2.1
  have ha : armLeft (m, m') = hat m := by simp [armLeft, hcut, hat_unit hu]
  have hb : armRight (m, m') = hat m' := by simp [armRight, hcut, hat_unit hv]
  have hab := (arm_facts hp).2.2
  rw [ha, hb] at hab
  rw [transport_eq hp, ha, hb]
  exact rotation_unit_apply hu hv hab

private theorem cut_map (g : Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : Amb n) :
    cut (g m, g m') = cut (m, m') := by
  simp only [cut, meanCut, angleCut, hat_map, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem transport_map (g : Amb n ≃ₗᵢ[ℝ] Amb n) (m m' v : Amb n) :
    transport (g m, g m') (g v) = g (transport (m, m') v) := by
  have hmid : mid (g m, g m') = g (mid (m, m')) := by
    simp only [mid, hat_map, ← map_add]
  have ha : armLeft (g m, g m') = g (armLeft (m, m')) := by
    simp only [armLeft, cut_map, hmid, hat_map, ← map_smul, ← map_add]
  have hb : armRight (g m, g m') = g (armRight (m, m')) := by
    simp only [armRight, cut_map, hmid, hat_map, ← map_smul, ← map_add]
  unfold transport
  rw [cut_map, ha, hb]
  split_ifs
  · rfl
  · simp only [rotation_apply, ← map_add, LinearIsometryEquiv.inner_map_map, ← map_smul,
      ← map_sub]

end

end CompactMeanTransport

open CompactMeanTransport in
theorem CompactMeanTransport.proof : CompactMeanTransport.Stmt := fun _ _ =>
  ⟨transport, transport_smooth, fun _ _ v => transport_norm _ v, transport_self,
    transport_back, fun _ _ hm hm' h => transport_hat hm hm' h, transport_map⟩

end SigmaModel
