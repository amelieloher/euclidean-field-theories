module

public import Phi44Eps.Proofs.S1314.Sources.PairFlow
public import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S5.Sources.Symmetric
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.OneLawControl

/-!
# Even and translation invariant functions of the source

Paper `paper/phi44eps.tex`, lines 5169 and 5200. The law `E_R` without source is invariant under `φ ↦ -φ` and under translations. A source of finite support is a weight, so the law at the transformed source is the image of the law at the source; for every source this follows from the
continuity in the source. So `log Z_R` and the mean of a quadratic form with a kernel `P(y-z)` are even and translation invariant (`isEvenJet_pairJet`, `isInvariantJet_pairJet`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed GrowingSource

/-- The transformation `φ ↦ c φ(e ·)` of the fields. -/
@[expose] def moveField (c : ℝ) (e : Site ≃ Site) (φ : Field) : Field := fun x => c * φ (e x)

variable {c : ℝ} {e : Site ≃ Site}

theorem finite_moveField {k : Field} (hk : k.support.Finite) : (moveField c e k).support.Finite :=
  (hk.preimage e.injective.injOn).subset fun _ hx => right_ne_zero_of_mul hx

theorem pairing_moveField (hc : c * c = 1) (k φ : Field) : fieldPairing (moveField c e k) (moveField c e φ) = fieldPairing k φ := by
  rw [fieldPairing, fieldPairing, ← e.tsum_eq fun x => k x * φ x]
  exact tsum_congr fun x => by rw [moveField, moveField, mul_mul_mul_comm, hc, one_mul]

private theorem continuous_moveField : Continuous (moveField c e) := by
  unfold moveField
  fun_prop

private theorem isLocal_comp {F : Field → ℝ} (hF : IsLocal F) (hc : c * c = 1) : IsLocal fun φ => F (moveField c e φ) := by
  obtain ⟨h1, s, C, h2, hC, h3⟩ := hF
  have hc1 : |c| = 1 := by
    have : |c| * |c| = 1 := by rw [← abs_mul, hc, abs_one]
    nlinarith [abs_nonneg c]
  refine ⟨h1.comp continuous_moveField, s.map e.toEmbedding, C, fun φ φ' h => h2 _ _ fun x hx => ?_, hC, fun φ => (h3 _).trans_eq ?_⟩
  · rw [moveField, moveField, h (e x) (mem_map_of_mem e.toEmbedding hx)]
  · simp only [sum_map, Equiv.coe_toEmbedding, moveField, abs_mul, hc1, one_mul]

/-- The laws at the transformed sources are the images of the laws. -/
@[expose] def Invariant (μ : Field → Measure Field) (c : ℝ) (e : Site ≃ Site) : Prop :=
  ∀ h, IsSource h → ∀ F : Field → ℝ, IsLocal F → ∫ φ, F φ ∂μ (moveField c e h) = ∫ φ, F (moveField c e φ) ∂μ h

private theorem cum_invariant {κ : Type*} [Fintype κ] [DecidableEq κ] {μ : Field → Measure Field} (hμ : Invariant μ c e) {h : Field} (hh : IsSource h) {F G : κ → Field → ℝ} (hF : ∀ k, IsLocal (F k)) (hG : ∀ k φ, F k (moveField c e φ) = G k φ) :
    jointCumulant (μ (moveField c e h)) F = jointCumulant (μ h) G := by
  unfold jointCumulant
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
  rw [hμ h hh _ (isLocal_prod Q hF)]
  simp only [hG]

variable {n : ℕ} {q : Fin n → Field} {h : Field}

theorem logZDeriv_move {μ : Field → Measure Field} (hμ : Invariant μ c e) (hc : c * c = 1) (hh : IsSource h) (hq : ∀ i, (q i).support.Finite) : logZDeriv (μ (moveField c e h)) (fun i => moveField c e (q i)) = logZDeriv (μ h) q :=
  cum_invariant hμ hh (fun i => LogZ.isLocal_fieldPairing (finite_moveField (hq i))) fun i φ => pairing_moveField hc (q i) φ

theorem pairCum_move {μ : Field → Measure Field} (hμ : Invariant μ c e) (hc : c * c = 1) (hh : IsSource h) (hq : ∀ i, (q i).support.Finite) (y z : Site) : pairCum (μ (moveField c e h)) y z (fun i => moveField c e (q i)) = pairCum (μ h) (e y) (e z) q := by
  refine cum_invariant hμ hh (fun i => ?_) fun i φ => ?_
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact (isLocal_apply y).mul (isLocal_apply z)
    · exact LogZ.isLocal_fieldPairing (finite_moveField (hq i))
  · refine Fin.cases ?_ (fun i => ?_) i
    · change c * φ (e y) * (c * φ (e z)) = φ (e y) * φ (e z)
      rw [mul_mul_mul_comm, hc, one_mul]
    · exact pairing_moveField hc (q i) φ

/-! ### The laws `E_{R,h}` -/

section Law

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem cutLaw_finite (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {k : Field} (hk : k.support.Finite) : cutLaw ε g lam R k = (cutLaw ε g lam R 0).tilted (fieldPairing k) := by
  have h1 := (sourceWeight.2 ε hε g lam (ENNReal.ofReal R) 0 k hgb (ENNReal.ofReal_pos.2 hR) (.inl (by simp)) hk).2.2
  rwa [zero_add, cutLawTop_ofReal ε g lam hR, cutLawTop_ofReal ε g lam hR] at h1

/-- The invariance at a source with finite support. -/
private theorem integral_finite (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (h0 : (cutLaw ε g lam R 0).map (moveField c e) = cutLaw ε g lam R 0) (hc : c * c = 1) {k : Field} (hk : k.support.Finite) {F : Field → ℝ} (hF : IsLocal F) :
    ∫ φ, F φ ∂cutLaw ε g lam R (moveField c e k) = ∫ φ, F (moveField c e φ) ∂cutLaw ε g lam R k := by
  have hm : AEMeasurable (moveField c e) (cutLaw ε g lam R 0) := continuous_moveField.measurable.aemeasurable
  have hL := LogZ.isLocal_fieldPairing (finite_moveField (c := c) (e := e) hk)
  have hE : Continuous fun φ => Real.exp (fieldPairing (moveField c e k) φ) := Real.continuous_exp.comp hL.continuous
  have key (G : Field → ℝ) (hG : Continuous G) : ∫ φ, G φ ∂cutLaw ε g lam R 0 = ∫ φ, G (moveField c e φ) ∂cutLaw ε g lam R 0 := by
    conv_lhs => rw [← h0]
    exact integral_map hm hG.measurable.aestronglyMeasurable
  rw [cutLaw_finite hε hgb hR hk, cutLaw_finite hε hgb hR (finite_moveField hk), integral_tilted, integral_tilted]
  simp only [smul_eq_mul]
  rw [key _ hE]
  refine (key (fun φ => Real.exp (fieldPairing (moveField c e k) φ) / _ * F φ) ((hE.div_const _).mul hF.continuous)).trans ?_
  simp only [pairing_moveField hc]

theorem exists_profile : ∃ ψ, IsCutoffProfile ψ := exists_cutoffProfile

/-- The invariance at every source. -/
theorem invariant_cutLaw (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (h0 : (cutLaw ε g lam R 0).map (moveField c e) = cutLaw ε g lam R 0) (hc : c * c = 1)
    (he : ∃ B, ∀ x, siteWeight (e x) ≤ B * siteWeight x) : Invariant (cutLaw ε g lam R) c e := fun h hh F hF => by
  obtain ⟨ψ, hψ⟩ := exists_profile
  obtain ⟨A, hA, hh'⟩ := exists_growsBy hh
  obtain ⟨B, hB⟩ := he
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  have hc1 : |c| = 1 := by
    have : |c| * |c| = 1 := by rw [← abs_mul, hc, abs_one]
    nlinarith [abs_nonneg c]
  have hgr {k : Field} (hk : GrowsBy A k) : HasGrowth A 1 k := fun x => by simpa [siteWeight] using hk x
  have hgr' {k : Field} (hk : GrowsBy A k) : HasGrowth (A * B) 1 (moveField c e k) := fun x => by
    rw [moveField, abs_mul, hc1, one_mul, pow_one]
    calc _ ≤ A * siteWeight (e x) := hk _
      _ ≤ A * (B * siteWeight x) := mul_le_mul_of_nonneg_left (hB x) (zero_le_one.trans hA)
      _ = _ := by rw [siteWeight]; ring
  have hcut (j : ℕ) : GrowsBy A (cutField (cutSeq ψ j) h) := hh'.cut ((isCutSeq hψ).mem j)
  have hfin (j : ℕ) : (cutField (cutSeq ψ j) h).support.Finite := ((isCutSeq hψ).finite j).subset fun x hx => left_ne_zero_of_mul hx
  have hlim (x : Site) : Tendsto (fun j => cutField (cutSeq ψ j) h x) atTop (𝓝 (h x)) := (isCutSeq hψ).tendsto h x
  have k1 := (sourceContinuous ε hε g lam (ENNReal.ofReal R) hgb (ENNReal.ofReal_pos.2 hR) ENNReal.ofReal_lt_top hχ' ℕ atTop (fun j => cutField (cutSeq ψ j) h) h A 1 (.of_forall fun j => hgr (hcut j)) (hgr hh') hlim).2
  have k2 := (sourceContinuous ε hε g lam (ENNReal.ofReal R) hgb (ENNReal.ofReal_pos.2 hR) ENNReal.ofReal_lt_top hχ' ℕ atTop (fun j => moveField c e (cutField (cutSeq ψ j) h)) (moveField c e h) (A * B) 1 (.of_forall fun j => hgr' (hcut j)) (hgr' hh')
    fun x => (hlim (e x)).const_mul c).2
  simp only [cutLawTop_ofReal ε g lam hR] at k1 k2
  have l1 := (isLocal_comp (c := c) (e := e) hF hc).tendsto_integral k1
  have l2 := hF.tendsto_integral k2
  exact tendsto_nhds_unique l2 (l1.congr fun j => (integral_finite hε hgb hR h0 hc (hfin j) hF).symm)

theorem cutLaw_neg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Invariant (cutLaw ε g lam R) (-1) (Equiv.refl Site) := by
  refine invariant_cutLaw hε hgb hR hχ ?_ (by norm_num) ⟨1, fun x => by simp⟩
  have hJ := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hR)
  have h1 := spinFlip.2 g (-lam) _ hgb hJ
  have e1 : (moveField (-1) (Equiv.refl Site)) = fun φ : Field => -φ := by
    funext φ x
    simp [moveField]
  rw [e1, ← cutLawTop_ofReal ε g lam hR]
  exact h1

theorem cutLaw_translate (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (a : Site) : Invariant (cutLaw ε g lam R) 1 (Equiv.subRight a) := by
  refine invariant_cutLaw hε hgb hR hχ ?_ (by norm_num) ⟨siteWeight (-a), fun x => ?_⟩
  · have hJ := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hR)
    have hex : FreeStateExists g (-lam) (interactionKernel ε lam (cutKernelTop ε (ENNReal.ofReal R))) 0 := (cutLaw_exists_zero hε hgb hR)
    have h1 := (freeStateInvariant.1 g (-lam) _ 0 hgb hJ le_rfl hex).1 (-a)
    have e1 : (moveField 1 (Equiv.subRight a)) = fun (φ : Field) x => φ (x + -a) := by
      funext φ x
      simp [moveField, sub_eq_add_neg]
    rw [e1, ← cutLawTop_ofReal ε g lam hR]
    exact h1
  · have := weight_add_le x (-a)
    rw [Equiv.subRight_apply, sub_eq_add_neg, mul_comm]
    exact this
where cutLaw_exists_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) : FreeStateExists g (-lam) (interactionKernel ε lam (cutKernelTop ε (ENNReal.ofReal R))) 0 :=
    (arbitraryFieldLattice ε hε g lam (ENNReal.ofReal R) 0 hgb (ENNReal.ofReal_pos.2 hR) (.inl (by simp))).1

end Law

/-! ### Functions of the source -/

theorem linearDir_smul {F : (Fin n → Field) → ℝ} (hF : LinearDir F) (a : ℝ) (hq : ∀ i, (q i).support.Finite) : F (fun i => a • q i) = a ^ n * F q := by
  have hq' (i : Fin n) : (a • q i).support.Finite := (hq i).subset (Function.support_const_smul_subset a (q i))
  rw [hF.expand hq, hF.expand hq', mul_sum]
  have hsub : (Fintype.piFinset fun i => (hq' i).toFinset) ⊆ Fintype.piFinset fun i => (hq i).toFinset :=
    Fintype.piFinset_subset _ _ fun i => by
      intro x hx
      simp only [Set.Finite.mem_toFinset, Function.mem_support, Pi.smul_apply, smul_eq_mul] at hx ⊢
      exact right_ne_zero_of_mul hx
  rw [sum_subset hsub fun x _ hx => ?_]
  · refine sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  · simp only [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have hi' : a * q i (x i) = 0 := by_contra fun h => by simp_all
    rw [prod_eq_zero (mem_univ i) (show (a • q i) (x i) = 0 from hi'), zero_mul]

variable {ι : Type*} {s : Set ι} {μ : ι → Field → Measure Field} {P : ι → Site → ℝ} {r : ι}

theorem isEvenJet_pairJet (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) (hi : Invariant (μ r) (-1) (Equiv.refl Site)) : IsEvenJet (pairJet (P r) (μ r)) := fun l hl h hh q hq => by
  have hh' : IsSource (-h) := by
    obtain ⟨a, ha⟩ := hh
    exact ⟨a, fun x => by simpa using ha x⟩
  have e1 (k : Field) : moveField (-1) (Equiv.refl Site) k = -k := by
    funext x
    simp [moveField]
  have h1 := linearDir_smul (linear_pairJet hμ hP hr hl hh') (-1) hq
  simp only [neg_smul, one_smul] at h1
  have h2 : pairJet (P r) (μ r) l (-h) (fun i => -q i) = pairJet (P r) (μ r) l h q := by
    simp only [pairJet, pairTerm]
    congr 1
    refine tsum_congr fun y => ?_
    have := pairCum_move hi (by norm_num) hh hq y.1 y.2
    simp only [e1, Equiv.refl_apply] at this
    rw [this]
  rw [h2] at h1
  have h3 : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  rw [h1, ← mul_assoc, h3, one_mul]

theorem isInvariantJet_pairJet (Q : Site → ℝ) {ν : Field → Measure Field} (hi : ∀ a, Invariant ν 1 (Equiv.subRight a)) : IsInvariantJet (pairJet Q ν) := fun a l _ h hh q hq => by
  have e1 (k : Field) : moveField 1 (Equiv.subRight a) k = fun x => k (x - a) := by
    funext x
    simp [moveField]
  simp only [pairJet, pairTerm]
  congr 1
  rw [← ((Equiv.subRight a).prodCongr (Equiv.subRight a)).tsum_eq fun y => Q (y.1 - y.2) * pairCum (ν h) y.1 y.2 q]
  refine tsum_congr fun y => ?_
  have := pairCum_move (hi a) (by norm_num) hh hq y.1 y.2
  simp only [e1] at this
  rw [this]
  simp

end Phi44Eps.Proofs.SourceFlow
