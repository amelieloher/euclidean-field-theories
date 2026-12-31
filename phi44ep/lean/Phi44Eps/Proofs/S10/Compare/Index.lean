module

public import Phi44Eps.Proofs.S10.Compare.Reads
public import Phi44Eps.Proofs.S10.LateLaw.Bounds
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LatticeOperations.Trees
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Norms.Trees
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Reindex

/-!
# The data of a running law

Paper `paper/phi44eps.tex`, lines 3646–3667. `lateData ε g lam R` contains the numbers and the measures of Section 7 at the length `R`; the trees of Section 7 are the leading terms of the continuum, with the first point moved to the origin.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow

/-- The data at the length `R`. -/
@[expose] noncomputable def lateData (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : LateData where
  y := runningMass ε g lam R
  x := scaledChi ε g lam R
  g := runningCoupling ε g lam R
  rho := massLoop ε g lam R
  tau := runningCoupling ε g lam R * couplingLoop ε g lam R
  beta := runningBeta ε g lam R
  er := couplingError ε g lam R
  P := siteMeasure R (profileWeight ε g lam R)
  K := siteMeasure R (smoothingKernel R)
  eta := siteMeasure R (profileDefect ε g lam R)
  Pdot := (alphaExp ε * runningMass ε g lam R) • (signedConv (signedConv (siteMeasure R (profileWeight ε g lam R)) (siteMeasure R (smoothingKernel R))) (siteMeasure R (profileWeight ε g lam R)) -
    siteMeasure R (profileWeight ε g lam R)) + siteMeasure R (profileDefect ε g lam R)
  M2 := latticeMeasure R (shapeWeight ε g lam R)
  M3 := latticeMeasure R (shapeWeight ε g lam R)
  M4 := latticeMeasure R (shapeWeight ε g lam R)
  E4 := latticeMeasure R (quarticRemainder ε g lam R)
  F4 := latticeMeasure R (quarticForcing ε g lam R)
  E4dot := jumps (signedConv (siteMeasure R (profileWeight ε g lam R)) (siteMeasure R (smoothingKernel R))) (alphaExp ε * runningMass ε g lam R) (latticeMeasure R (quarticRemainder ε g lam R)) +
    (ε + 4 * massLoop ε g lam R) • latticeMeasure R (quarticRemainder ε g lam R) + latticeMeasure R (quarticForcing ε g lam R)
  E6 := latticeMeasure R (sexticRemainder ε g lam R)
  F6 := latticeMeasure R (sexticForcing ε g lam R)
  E6dot := jumps (signedConv (siteMeasure R (profileWeight ε g lam R)) (siteMeasure R (smoothingKernel R))) (alphaExp ε * runningMass ε g lam R) (latticeMeasure R (sexticRemainder ε g lam R)) +
    (-(6 - 3 * alphaExp ε - 6 * massLoop ε g lam R)) • latticeMeasure R (sexticRemainder ε g lam R) + latticeMeasure R (sexticForcing ε g lam R)

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The laws of the displacements -/

theorem kernel_summable (R : ℝ) : Summable fun x => |smoothingKernel R x| := (Present.hasSum_kernel R).summable.abs

theorem kernel_neg (R : ℝ) (x : Site) : smoothingKernel R (-x) = smoothingKernel R x := FlowRunning.smoothingKernel_neg R x

theorem profile_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : profileWeight ε g lam R (-x) = profileWeight ε g lam R x := by rw [profileWeight, profileWeight, Scaled.twoPoint_neg hp hR]

private theorem siteConv_neg {p q : Site → ℝ} (hp : ∀ x, p (-x) = p x) (hq : ∀ x, q (-x) = q x) (x : Site) : siteConv p q (-x) = siteConv p q x := by
  rw [siteConv, siteConv, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Equiv.neg_apply, hp, ← hq, neg_sub, sub_neg_eq_add, neg_add_eq_sub, ← hq, neg_sub]

theorem jump_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : jumpWeight ε g lam R (-x) = jumpWeight ε g lam R x := siteConv_neg (profile_neg hp hR) (kernel_neg R) x

/-- `η_R` is even: the derivative of `P_R` is even. -/
theorem defect_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (x : Site) : profileDefect ε g lam R (-x) = profileDefect ε g lam R x := by
  obtain ⟨-, h, -⟩ := scaledFlow ε g lam R hp hR hχ
  have h1 := h x
  have h2 := (h (-x)).congr_of_eventuallyEq (f₁ := fun r => profileWeight ε g lam r x) (by
    filter_upwards [lt_mem_nhds hR] with r hr
    exact (profile_neg hp hr x).symm)
  have h3 := mul_left_cancel₀ (inv_ne_zero hR.ne') (h1.unique h2)
  rw [siteConv_neg (jump_neg hp hR) (profile_neg hp hR), profile_neg hp hR] at h3
  linarith

theorem siteMeasure_neg {q : Site → ℝ} (hq : Summable fun x => |q x|) (h : ∀ x, q (-x) = q x) : (siteMeasure R q).map (fun v => -v) = siteMeasure R q := by
  change (atoms q (scaledSite R)).map _ = atoms q (scaledSite R)
  rw [atoms_map hq _ measurable_neg, ← atoms_congr_equiv hq _ (Equiv.neg Site)]
  congr 1
  · funext x
    exact h x
  · funext x
    ext k
    simp [scaledSite, siteToSpace]

theorem siteMeasure_mass {q : Site → ℝ} {c : ℝ} (h : HasSum q c) : siteMeasure R q Set.univ = c := by
  rw [← integral_indicator_set _ MeasurableSet.univ]
  refine (integral_atoms h.summable.abs (scaledSite R) (measurable_one.indicator MeasurableSet.univ) (abs_indicator_le _)).trans ?_
  rw [← h.tsum_eq]
  exact tsum_congr fun x => by rw [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]

theorem dOne_siteMeasure_le {q : Site → ℝ} (hq : Summable fun x => |q x|) : dOne (siteMeasure R q) ≤ siteSum R q := lintegral_variation_atoms_le hq (scaledSite R)

/-! ### The trees -/

private theorem map_sum_pin [NeZero 4] {m : ℕ} [NeZero m] {κ : Type*} (s : Finset κ) (μ : κ → SignedMeasure (Fin m → Space)) (hm : Measurable (pinConfig : (Fin m → Space) → _)) :
    (∑ k ∈ s, μ k).map pinConfig = ∑ k ∈ s, (μ k).map pinConfig := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_map_bdd _ hm hf hB, VectorMeasure.integral_finsetSum_vectorMeasure fun i _ => integrable_bdd _ (f := fun x => f (pinConfig x)) (hf.comp hm) fun _ => hB _,
    VectorMeasure.integral_finsetSum_vectorMeasure fun i _ => integrable_bdd _ hf hB]
  exact sum_congr rfl fun i _ => (integral_map_bdd _ hm hf hB).symm

private theorem measurable_pin (m : ℕ) [NeZero m] : Measurable (pinConfig : (Fin m → Space) → _) := by
  unfold pinConfig
  fun_prop

private theorem update_site {κ : Type*} [DecidableEq κ] (p η : Site → ℝ) (j : κ) :
    (fun i => siteMeasure R (Function.update (fun _ : κ => p) j η i)) = Function.update (fun _ => siteMeasure R p) j (siteMeasure R η) := by
  funext i
  by_cases hi : i = j
  · subst hi; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

private theorem update_summable {κ : Type*} [DecidableEq κ] {p η : Site → ℝ} (hp : Summable fun x => |p x|) (hη : Summable fun x => |η x|) (j i : κ) :
    Summable fun x => |Function.update (fun _ : κ => p) j η i x| := by
  by_cases hi : i = j
  · subst hi; simpa only [Function.update_self] using hη
  · simpa only [Function.update_of_ne hi] using hp

theorem reads_quarticT (hP : Summable fun x => |profileWeight ε g lam R x|) :
    IsShapeWeight (quarticTree ε g lam R : (Fin 4 → Site) → ℝ) ∧ Reads R (quarticTree ε g lam R) ((quarticT (siteMeasure R (profileWeight ε g lam R))).map pinConfig) := by
  obtain ⟨h1, h2⟩ := star_operation (m := 3) R (fun _ => profileWeight ε g lam R) fun _ => hP
  exact ⟨h1, h1.2, h2⟩

theorem reads_quarticD (hP : Summable fun x => |profileWeight ε g lam R x|) {η : Site → ℝ} (hη : Summable fun x => |η x|) :
    Reads R (quarticTreeDeriv ε g lam R η : (Fin 4 → Site) → ℝ) ((quarticD (siteMeasure R (profileWeight ε g lam R)) (siteMeasure R η)).map pinConfig) := by
  rw [quarticD, map_sum_pin _ _ (measurable_pin 4)]
  refine Reads.sum univ (w := fun j => starShape (Function.update (fun _ => profileWeight ε g lam R) j η)) fun j _ => ?_
  obtain ⟨h1, h2⟩ := star_operation (m := 3) R (Function.update (fun _ => profileWeight ε g lam R) j η) (update_summable hP hη j)
  rw [update_site] at h2
  exact ⟨h1.2, h2⟩

private theorem pair6_eq (B : Finset (Fin 6)) (q₀ : Site → ℝ) (q : Fin 6 → Site → ℝ) (h₀ : Summable fun x => |q₀ x|) (h : ∀ i, Summable fun x => |q i x|) :
    Reads R (pairShape B q₀ q) ((pair6 B (siteMeasure R q₀) fun i => siteMeasure R (q i)).map pinConfig) := by
  obtain ⟨h1, h2⟩ := pair_operation (m := 5) R B q₀ q h₀ h
  exact ⟨h1.2, h2⟩

theorem reads_sexticT (hP : Summable fun x => |profileWeight ε g lam R x|) (B : Finset (Fin 6)) :
    Reads R (sexticTree ε g lam R B) ((sexticT (siteMeasure R (profileWeight ε g lam R)) B).map pinConfig) := pair6_eq B _ _ hP fun _ => hP

theorem reads_sexticD (hP : Summable fun x => |profileWeight ε g lam R x|) {η : Site → ℝ} (hη : Summable fun x => |η x|) (B : Finset (Fin 6)) :
    Reads R (sexticTreeDeriv ε g lam R η B) ((sexticD (siteMeasure R (profileWeight ε g lam R)) (siteMeasure R η) B).map pinConfig) := by
  have hm := measurable_pin 6
  have e : (sexticD (siteMeasure R (profileWeight ε g lam R)) (siteMeasure R η) B).map pinConfig = (pair6 B (siteMeasure R η) fun _ => siteMeasure R (profileWeight ε g lam R)).map pinConfig +
      ∑ j, (pair6 B (siteMeasure R (profileWeight ε g lam R)) (Function.update (fun _ => siteMeasure R (profileWeight ε g lam R)) j (siteMeasure R η))).map pinConfig := by
    rw [← map_sum_pin _ _ hm, sexticD]
    refine ext_integral fun f hf hB => ?_
    have hB' (z : Fin 6 → Space) : |f (pinConfig z)| ≤ 1 := hB _
    rw [integral_add_bdd _ _ hf hB, integral_map_bdd _ hm hf hB, integral_map_bdd _ hm hf hB, integral_map_bdd _ hm hf hB, integral_add_bdd _ _ (f := fun z => f (pinConfig z)) (hf.comp hm) hB']
  rw [e]
  refine (pair6_eq B η (fun _ => profileWeight ε g lam R) hη fun _ => hP).add (Reads.sum univ (w := fun j => pairShape B (profileWeight ε g lam R) (Function.update (fun _ => profileWeight ε g lam R) j η))
    fun j _ => ?_)
  have h := pair6_eq (R := R) B (profileWeight ε g lam R) (Function.update (fun _ => profileWeight ε g lam R) j η) hP (update_summable hP hη j)
  rwa [update_site] at h

end Phi44Eps.Proofs.Compare
