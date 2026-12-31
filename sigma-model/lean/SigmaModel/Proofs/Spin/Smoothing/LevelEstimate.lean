module

public import SigmaModel.Proofs.Spin.Smoothing.TorusScore
public import SigmaModel.Proofs.Spin.Smoothing.Geometry
public import SigmaModel.Proofs.Spin.Smoothing.TrueAction
public import SigmaModel.Proofs.Spin.Smoothing.Main
public import SigmaModel.Proofs.Spin.Smoothing.RoughLocality
public import SigmaModel.Proofs.Spin.Smoothing.RoughJets
public import SigmaModel.Statements.Spin.Action
public import SigmaModel.Proofs.Loc.History.Marginals

/-!
# Score transfer on a compatible rectangular history

The same signed patch formula gives the derivative estimate on each periodic
history in SpinActionSmoothing (L3275–L3285).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.SpinSmoothing

open Bg

private theorem read_patch {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G) {σ : ℝ}
    (hT : T.Long (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1)) (q : Config G n) (a : G) (e : Sph n)
    (F : Config Lattice n → ℝ) (hF : DependsOn F (spinActionPatch σ 0 : Set Lattice)) :
    F (extend_patch e (fun x => q (windowEmbedding T _ hT a x))) =
      F (fun x => q (T.proj (x + T.lift a))) := by
  apply hF
  intro x hx
  change x ∈ spinWindow 0 ⌈σ ^ 6⌉₊ at hx
  simp only [extend_patch, dite_eq_left hx, windowEmbedding, Function.Embedding.coeFn_mk,
    map_add, T.proj_lift, add_comm]

private theorem read_patch_translation {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    {σ : ℝ} (hT : T.Long (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1)) (q : Config G n) (a : G)
    (e : Sph n) (F : Lattice → Config Lattice n → ℝ)
    (hF : DependsOn (F 0) (spinActionPatch σ 0 : Set Lattice))
    (ht : ∀ z p, F z p = F 0 (fun x => p (x + z))) :
    F 0 (extend_patch e (fun x => q (windowEmbedding T _ hT a x))) =
      F (T.lift a) (fun x => q (T.proj x)) :=
  (read_patch T hT q a e (F 0) hF).trans (ht (T.lift a) (fun x => q (T.proj x))).symm

private theorem fold_patch_traces {n : ℕ} {G J : Type} [AddCommGroup G] [Fintype G] [Fintype J]
    (T : Periods G) {σ : ℝ} (hT : T.Long (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1))
    (U V : Lattice → Config Lattice n → ℝ)
    (hU : DependsOn (U 0) (spinActionPatch σ 0 : Set Lattice))
    (hV : DependsOn (V 0) (spinActionPatch σ 0 : Set Lattice))
    (htU : ∀ z p, U z p = U 0 (fun x => p (x + z)))
    (htV : ∀ z p, V z p = V 0 (fun x => p (x + z))) (e : Sph n)
    (c : J → ℝ) :
    let S := spinActionPatch σ 0
    let E (a : G) : S ↪ G := windowEmbedding T _ hT a
    ∀ (M F : (S → Amb n) → ℝ) (g : J → (S → Amb n) → ℝ),
      (∀ p : Config S n, M (ambientConfig p) = U 0 (extend_patch e p)) →
      (∀ p : Config S n, F (ambientConfig p) =
        U 0 (extend_patch e p) + V 0 (extend_patch e p)) →
      let R (v : S → Amb n) := (∑ j, c j • g j v) - M v
      (∀ q : Config G n,
        (∑ a, F (patchRestriction (E a) (ambientConfig q))) =
          spinActionFold T (fun a p => U a p + V a p) q) ∧
      (∀ q : Config G n,
        (∑ a, ∑ j, c j • g j (patchRestriction (E a) (ambientConfig q))) =
          spinActionFold T (fun a p => U a p + spinActionTranslate R a p) q) := by
  intro S E M F g hM hF R
  constructor
  · intro q
    apply Finset.sum_congr rfl
    intro a _
    change F (ambientConfig (fun y => q (E a y))) = _
    rw [hF]
    exact congrArg₂ (· + ·) (read_patch_translation T hT q a e U hU htU)
      (read_patch_translation T hT q a e V hV htV)
  · intro q
    apply Finset.sum_congr rfl
    intro a _
    have hm : M (patchRestriction (E a) (ambientConfig q)) =
        U (T.lift a) (fun z => q (T.proj z)) := by
      change M (ambientConfig (fun y => q (E a y))) = _
      rw [hM]
      exact read_patch_translation T hT q a e U hU htU
    have he : (fun y : S => (q (T.proj (T.lift a + y.1)) : Amb n)) =
        patchRestriction (E a) (ambientConfig q) := by
      funext y
      change (q (T.proj (T.lift a + y.1)) : Amb n) = (q (a + T.proj y.1) : Amb n)
      rw [map_add, T.proj_lift]
    change (∑ j, c j • g j (patchRestriction (E a) (ambientConfig q))) =
      U (T.lift a) (fun z => q (T.proj z)) + R (fun y => q (T.proj (T.lift a + y.1)))
    rw [← hm, he]
    dsimp only [R]
    ring

theorem level_score_bound (n m : ℕ) (hn : 3 ≤ n) :
    ∃ Ct Cw : ℝ, 0 < Ct ∧ 0 < Cw ∧
      ∀ (X : TorusChain) (K : StepRules) (i : ℕ) (b : ℕ → ℝ) (β σ D R B : ℝ)
        (t c : Fin (m + 1) → ℝ) (p : ℝ≥0) (s : StepScales n) (Agrid : ℕ → ℝ)
        (κ : Lattice → ℝ) (Y : BulkPart ℝ n) (e : Sph n),
        let S := spinActionPatch σ 0
        ∀ (M F : (S → Amb n) → ℝ) (G : Fin (m + 1) → (S → Amb n) → ℝ),
        3 ≤ σ → 2 ≤ b i → (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1) ^ 2 ≤ b i →
        (X.per i).Long (4 * (⌈σ ^ 6⌉₊ : ℝ) + 1) →
        0 ≤ D → 0 ≤ R → 0 ≤ B → 8 * B * (b i ^ 4)⁻¹ * b i ≤ Real.log 2 →
        1 ≤ p → (∀ j, 0 < t j ∧ t j ≤ 1) →
        (∀ k ≤ m, (∑ j, c j * t j ^ k) = if k = 0 then 1 else 0) →
        X.IsCompatible K.grid i → (∀ j < i, (K.grid j).IsRegular Agrid ∧ 0 < b j) →
        Y.IsRegular K.sym 8 (s.M i) (s.u i) 64 (s.δ i) (s.ω i) →
        ContDiff ℝ (⊤ : ENat) M → ContDiff ℝ 1 F →
        (∀ j, ContDiff ℝ (⊤ : ENat) (G j)) →
        (∀ q, M (ambientConfig q) = spinActionMain K i σ (b i) κ 0 (extend_patch e q)) →
        (∀ q, F (ambientConfig q) =
          spinActionMain K i σ (b i) κ 0 (extend_patch e q) +
            spinActionRough Y (s.M i) (s.u i) σ 0 (extend_patch e q)) →
        (∀ j (q : Config S n), G j (ambientConfig q) =
          zonalAverage ((b i ^ 4)⁻¹ * t j) (F ∘ ambientConfig) q) →
        (∀ q : Config (X.Grp i) n, ∀ w : LocWord (X.Grp i) n, w.IsUnit → w.length = 1 →
          |locWordDeriv w (X.locAction K.grid b β i) q| ≤ B) →
        (∀ q : Config (X.Grp i) n, ∀ w : LocWord (X.Grp i) n, w.IsUnit →
          1 ≤ w.length → w.length ≤ m + 2 →
            |locWordDeriv w (X.locAction K.grid b β i) q| ≤ D * b i ^ (m + 2)) →
        SpinScoreLe K X β b i
          (fun x q => spinActionMain K i σ (b i) κ x q +
            spinActionRough Y (s.M i) (s.u i) σ x q) p R →
        let rem : (S → Amb n) → ℝ := fun v => (∑ j, c j • G j v) - M v
        SpinScoreLe K X β b i
          (fun x q => spinActionMain K i σ (b i) κ x q + spinActionTranslate rem x q)
          p (Ct * (∑ j, |c j|) * D / b i ^ (2 * m + 1) + Cw * (∑ j, |c j|) * R) := by
  classical
  obtain ⟨Ct, Cw, hCt, hCw, hscore⟩ := patch_score_smoothing n m (by omega)
  refine ⟨Ct, Cw, hCt, hCw, ?_⟩
  intro X K i b β σ D R B t c p s Agrid κ Y e S M F G hσ hb hsize hT hD hR hB hsmall hp
    ht hc hCompat hStep hY hM hF hG hMtrace hFtrace hGtrace hFirst hJet hRough rem
  let T := X.per i
  let E (a : X.Grp i) : S ↪ X.Grp i := windowEmbedding T _ hT a
  let U := ambientLocAction (n := n) X K.grid b β i
  let F' := fun v : X.Grp i → Amb n => ∑ a, F (patchRestriction (E a) v)
  let G' := fun v : X.Grp i → Amb n => ∑ a, ∑ j, c j • G j (patchRestriction (E a) v)
  let d := X.locDensity (n := n) K.grid b β i
  have hu := ambientLocAction_smooth hn X K.grid b β Agrid i hStep
  have hden (q : Config (X.Grp i) n) : d q = Real.exp (-U (ambientConfig q)) := by
    have hh := LocHistoryMarginals.proof n hn K.grid Agrid b β i X hCompat hStep
    have hdpos : 0 < X.locDensity K.grid b β i q := (hh.2 (Fin.last i)).2.1 q
    change X.locDensity K.grid b β i q = _
    rw [show U (ambientConfig q) = X.locAction K.grid b β i q from
      ambientLocAction_trace X K.grid b β i q, TorusChain.locAction, neg_neg, Real.exp_log hdpos]
  have hμ : IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β i) :=
    ((LocHistoryMarginals.proof n hn K.grid Agrid b β i X hCompat hStep).2 (Fin.last i)).2.2.1
  have hUtrace (q : Config (X.Grp i) n) :
      U (ambientConfig q) = X.locAction K.grid b β i q :=
    ambientLocAction_trace X K.grid b β i q
  have hword (w : LocWord (X.Grp i) n) (q : Config (X.Grp i) n) (hw : w.IsUnit) :
      rotWord w U (ambientConfig q) = locWordDeriv w (X.locAction K.grid b β i) q :=
    (LocNear.ambient_word_jet w hw q _ _ hUtrace (hu.of_le (by simp)).contDiffAt).symm
  have hfc : ContDiff ℝ 1 F' := ContDiff.sum fun a _ => hF.comp (patchRestriction (E a)).contDiff
  have hgc : ContDiff ℝ (⊤ : ENat) G' := ContDiff.sum fun a _ =>
    ContDiff.sum fun j _ => ((hG j).comp (patchRestriction (E a)).contDiff).const_smul _
  obtain ⟨hftrace, hgtrace⟩ :=
    fold_patch_traces T hT (spinActionMain K i σ (b i) κ)
      (spinActionRough Y (s.M i) (s.u i) σ) (main_dependsOn K i hσ (b i) κ)
      (rough_dependsOn hY.smooth 0) (main_translate K i σ (b i) κ)
      (rough_translate hY σ) e c M F G hMtrace hFtrace
  intro w hl hw
  obtain ⟨⟨x, A⟩, rfl⟩ := List.length_eq_one_iff.mp hl
  have hA := hw (x, A) (by simp)
  let H := activeWindow T x ⌈σ ^ 6⌉₊
  have hH (a : X.Grp i) (ha : x ∈ Set.range (E a)) (y : S) : E a y ∈ H := by
    obtain ⟨z, hzx⟩ := ha
    exact in_activeWindow T z y hzx
  have hcard : (H.card : ℝ) ≤ b i := by
    refine (Nat.cast_le.mpr (activeWindow_card T x _)).trans ?_
    push_cast
    exact hsize
  have hshift := hsmall.trans' (mul_le_mul_of_nonneg_left hcard (by positivity :
    0 ≤ 8 * B * (b i ^ 4)⁻¹))
  have h₁ (q : Config (X.Grp i) n) y W (hW : SpinSkew W) (hnW : ‖W‖ ≤ 1) :
      |rotDeriv y W U (ambientConfig q)| ≤ B := by
    change |rotWord [(y, W)] U (ambientConfig q)| ≤ _
    rw [hword _ _ (by simpa [LocWord.IsUnit] using And.intro hW hnW)]
    exact hFirst q _ (by simpa [LocWord.IsUnit] using And.intro hW hnW) rfl
  have h₂ (q : Config (X.Grp i) n) (w : LocWord (X.Grp i) n)
      (hw₀ : 1 ≤ w.length) (hwn : w.length ≤ m + 2) (hw : w.IsUnit) :
      ‖rotWord w U (ambientConfig q)‖ ≤ D * b i ^ (m + 2) := by
    rw [Real.norm_eq_abs, hword w q hw]
    exact hJet q w hw hw₀ hwn
  have hRnorm := (hRough [(x, A)] rfl hw).2
  have hfd (q : Config (X.Grp i) n) :
      locWordDeriv [(x, A)] (fun q => X.locAction K.grid b β i q -
        spinActionFold T (fun z p => spinActionMain K i σ (b i) κ z p +
          spinActionRough Y (s.M i) (s.u i) σ z p) q) q =
          rotDeriv x A U (ambientConfig q) - rotDeriv x A F' (ambientConfig q) := by
    rw [LocNear.ambient_word_jet _ hw q _ (fun v => U v - F' v)
      (fun p => congrArg₂ (· - ·) (hUtrace p) (hftrace p))
      ((hu.of_le (by simp)).sub hfc).contDiffAt]
    simp only [rotWord, rotDeriv]
    rw [fderiv_fun_sub ((hu.differentiable (by simp)).differentiableAt)
      ((hfc.differentiable (by norm_num)).differentiableAt), sub_apply]
  change eLpNorm (locWordDeriv [(x, A)] (fun q =>
    X.locAction K.grid b β i q -
      spinActionFold T (fun z p => spinActionMain K i σ (b i) κ z p +
        spinActionRough Y (s.M i) (s.u i) σ z p) q)) (p : ℝ≥0∞)
          (X.locMarginal K.grid b β i) ≤ ENNReal.ofReal R at hRnorm
  rw [funext hfd] at hRnorm
  have hGnorm := hscore E H x (b i) B D R t c p U F G A d hH hb hcard hB hD hR hshift hp ht hc
    hu hF hG hGtrace hA.1 hA.2 hden h₁ h₂ hμ hRnorm
  have hgd (q : Config (X.Grp i) n) :
      locWordDeriv [(x, A)] (fun q => X.locAction K.grid b β i q -
        spinActionFold T (fun z p => spinActionMain K i σ (b i) κ z p +
          spinActionTranslate rem z p) q) q =
        rotDeriv x A U (ambientConfig q) - rotDeriv x A G' (ambientConfig q) := by
    rw [LocNear.ambient_word_jet _ hw q _ (fun v => U v - G' v)
      (fun p => congrArg₂ (· - ·) (hUtrace p) (hgtrace p))
      ((hu.sub hgc).of_le (by simp)).contDiffAt]
    simp only [rotWord, rotDeriv]
    rw [fderiv_fun_sub ((hu.differentiable (by simp)).differentiableAt)
      ((hgc.differentiable (by simp)).differentiableAt), sub_apply]
  change StronglyMeasurable (locWordDeriv [(x, A)] (fun q =>
    X.locAction K.grid b β i q -
      spinActionFold T (fun z p => spinActionMain K i σ (b i) κ z p +
        spinActionTranslate rem z p) q)) ∧ _
  rw [funext hgd]
  have hcont : Continuous (ambientConfig : Config (X.Grp i) n → X.Grp i → Amb n) :=
    continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)
  refine ⟨?_, hGnorm⟩
  apply Continuous.stronglyMeasurable
  have h₁U := (hu.of_le (show (1 : WithTop ENat) ≤ ↑(⊤ : ENat) by simp))
  have h₁G := (hgc.of_le (show (1 : WithTop ENat) ≤ ↑(⊤ : ENat) by simp))
  have hg := (siteGenerator x A).continuous
  exact (((h₁U.continuous_fderiv one_ne_zero).clm_apply hg).comp hcont).sub
    (((h₁G.continuous_fderiv one_ne_zero).clm_apply hg).comp hcont)

end SigmaModel.SpinSmoothing

