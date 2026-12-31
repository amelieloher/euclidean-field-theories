module

public import SigmaModel.Proofs.Spin.Auxiliary.PotentialGraph
public import SigmaModel.Defs.Spin.Action
import SigmaModel.Proofs.Lift.FlatKinetic.RotationJets
import SigmaModel.Proofs.Spin.Auxiliary.ChartJets
import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales

/-!
# Smooth action remainder for `SpinAuxPotentialBound.Stmt`
L3295 and L3326. Differentiate the sphere graph first, then compose with the
normalized clipping coordinates.
-/

public section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore

/-- A rotation-word bound transfers to the clipped graph on a finite patch. -/
theorem remainder_atom (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype I] [DecidableEq I] (p : E) (e : Sph n)
      (u : E → I → Amb n) (f : (I → Amb n) → ℝ) (g S A N : ℝ),
      0 < g → 1 ≤ S → 1 ≤ A → 0 ≤ N → g * S ≤ 1 / 64 →
      (∀ i, ‖u p i‖ ≤ 1) → JetAt 4 u p A →
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f →
      (∀ (w : LocWord I n) (q : Config I n), w.IsUnit → w.length ≤ 4 →
        g ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤ N) →
      JetAt 4 (fun x => f (fun i => graphSpin e ((g * S) • u x i))) p
        (24 * (N * S ^ 4 * (1 + (Fintype.card I : ℝ) * B) ^ 4) * A ^ 4) := by
  obtain ⟨K, hK, hj⟩ := graphSpin_jet n 4
  let B := 1 + (Fintype.card (Bg.RotPlane n) : ℝ) * 2 ^ (2 * (4 : ℕ)) * K ^ 2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 1 ≤ B := le_add_of_nonneg_right (by dsimp [B]; positivity)
  refine ⟨B, hB, ?_⟩
  intro E I _ _ _ _ p e u f g S A N hg hS hA hN hsmall hu hU hf hw
  let t := g * S
  let Q := fun (v : I → Amb n) i => (graphSpin e (t • v i) : Amb n)
  let D := 1 + (Fintype.card I : ℝ) * B
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have ht : 0 < t := mul_pos hg (zero_lt_one.trans_le hS)
  have ht₁ : t ≤ 1 := hsmall.trans (by norm_num)
  have hsize : (Fintype.card (I × Bg.RotPlane n) : ℝ) * (2 ^ (2 * (4 : ℕ)) * K ^ 2) ≤ D := by
    rw [Fintype.card_prod, Nat.cast_mul]
    dsimp [B, D]
    have h := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
    nlinarith only [h]
  have hQ (i : I) : ContDiffAt ℝ 4 (fun v => Q v i) (u p) ∧ ∀ j ≤ 4,
      ‖iteratedFDeriv ℝ j (fun v => Q v i) (u p)‖ ≤ K * t ^ j := by
    let L : (I → Amb n) →L[ℝ] Amb n := proj i
    have hL : ‖L‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by
      change ‖v i‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using norm_le_pi_norm v i
    have hp' : ‖t • L (u p)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact ((mul_le_of_le_one_right ht.le (hu i)).trans hsmall).trans_lt (by norm_num)
    exact hj L e (u p) t hL ht.le hp'
  have hr (w : LocWord I n) (hw₁ : w.IsUnit) (hw₂ : w.length ≤ 4) :
      ‖Bg.rotWord w f (Q (u p))‖ ≤ (N * S ^ 4) / t ^ w.length := by
    let q : Config I n := fun i => graphSpin e (t • u p i)
    have H := hw w q hw₁ hw₂
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    rw [Real.norm_eq_abs, mul_comm]
    change (g * S) ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤ _
    rw [mul_pow, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS hw₂) hN)
  have hR : JetAt 4 (f ∘ Q) (u p) (N * S ^ 4 * D ^ 4) := by
    refine ⟨(hf.of_le (by simp : (4 : WithTop ENat) ≤ (⊤ : ENat))).contDiffAt.comp (u p)
      (contDiffAt_pi.mpr fun i => (hQ i).1), fun j hj' => ?_⟩
    have h := LiftFlatProof.rotation_pullback Q f 4 hK ht ht₁ (by positivity : 0 ≤ N * S ^ 4)
      hD hsize (fun i => (hQ i).1) hf (fun v i => norm_eq_of_mem_sphere (graphSpin e (t • v i)))
      (fun i => (hQ i).2) hr j hj'
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hj') (by positivity))
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simpa only [Function.comp_def, Q, t, D, max_eq_right hA, hfac] using hU.comp hR

/-- Sum the smooth action terms using the cardinality of their common patch. -/
theorem remainder_fold (n : ℕ) (A : ℝ) (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup X] [Fintype X]
      (T : Periods X) (p : E) (e : Sph n) (u : E → X → Amb n) (q : E → Config X n)
      (σ g N : ℝ), 1 ≤ σ → 0 < g → 0 ≤ N → 2 * g * σ ^ 20 ≤ 1 / 64 →
      (∀ i, ‖u p i‖ ≤ 1) → (∀ x i, ‖u x i‖ ≤ 1) →
      (∀ x i, inner ℝ (e : Amb n) (u x i) = 0) →
      (∀ x i, (q x i : Amb n) =
        Real.sqrt (1 - (2 * g * σ ^ 20) ^ 2 * ‖u x i‖ ^ 2) • (e : Amb n) +
          (2 * g * σ ^ 20) • u x i) →
      (∀ i, JetAt 4 (fun x => u x i) p A) →
      ∀ f : (spinActionPatch σ 0 → Amb n) → ℝ,
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f →
      (∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
        w.IsUnit → w.length ≤ 4 →
        g ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤ N) →
      JetAt 4 (fun x => spinActionFold T (spinActionTranslate f) (q x)) p
        ((Fintype.card X : ℝ) * C * N * σ ^ 128) := by
  classical
  obtain ⟨B, hB, h⟩ := remainder_atom n
  let C := 24 * 16 * (1 + 25 * B) ^ 4 * A ^ 4
  have h₀ : 1 ≤ 1 + 25 * B := by linarith
  have hC : 1 ≤ C := by
    dsimp [C]
    have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) h₀) (one_le_pow₀ (n := 4) hA)
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro E X _ _ _ _ T p e u q σ g N hσ hg hN hsmall hu₀ hu htan hq hU f hf hw
  let P := spinActionPatch σ 0
  let S := 2 * σ ^ 20
  let t := g * S
  have hτ : t = 2 * g * σ ^ 20 := by dsimp [t, S]; ring
  have ht : t ≤ 1 / 64 := hτ.trans_le hsmall
  have hS : 1 ≤ S := by
    dsimp [S]
    linarith [one_le_pow₀ (n := 20) hσ]
  have hAtom (o : X) : JetAt 4
      (fun x => spinActionTranslate f (T.lift o) (fun i => q x (T.proj i))) p
      (C * N * σ ^ 128) := by
    let s := fun i : P => T.proj (T.lift o + i.1)
    let U := fun x i => u x (s i)
    have h₂ : JetAt 4 U p A := jet_pi (zero_le_one.trans hA) (fun i => hU (s i))
    have he : (fun x => spinActionTranslate f (T.lift o) (fun i => q x (T.proj i))) =
        (fun x => f (fun i => (graphSpin e (t • U x i) : Amb n))) := by
      funext x
      apply congrArg f
      funext i
      have hti : ‖t • U x i‖ ≤ 1 := by
        have ht₀ : 0 ≤ t := by positivity
        rw [norm_smul, Real.norm_of_nonneg ht₀]
        exact ((mul_le_of_le_one_right ht₀ (hu x (s i))).trans ht).trans (by norm_num)
      change (q x (s i) : Amb n) = _
      rw [graphSpin_tangent e _ (htan x (s i)) hti, hτ]
      exact hq x (s i)
    rw [he]
    have H := h p e U f g S A N hg hS hA hN ht (fun i => hu₀ (s i)) h₂ hf hw
    refine H.mono ?_
    have hcard : (Fintype.card P : ℝ) ≤ 25 * σ ^ 12 := patch_card_bound hσ
    have hbound : 1 + (Fintype.card P : ℝ) * B ≤ (1 + 25 * B) * σ ^ 12 := by
      nlinarith only [mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hB),
        one_le_pow₀ (n := 12) hσ]
    calc
      _ ≤ 24 * (N * S ^ 4 * (((1 + 25 * B) * σ ^ 12) ^ 4)) * A ^ 4 := by gcongr
      _ = _ := by dsimp [C, S]; ring
  have hs := JetAt.sum Finset.univ (fun o _ => hAtom o)
  simpa only [spinActionFold, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc] using hs

end SigmaModel.SpinAuxPotential
