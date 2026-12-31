module

public import SigmaModel.Proofs.Lift.SourceExpansion.ChartVelocity
public import SigmaModel.Proofs.Lift.SourceExpansion.AnchoredDerivative
import SigmaModel.Proofs.Tools.CommonChart.Jets
import SigmaModel.Proofs.Spin.Auxiliary.ChartJets
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth

/-!
# Uniform jets of the rotation velocity (L4028–L4035)

The inverse chart is smooth on a fixed compact set of nonantipodal pole and spin
triples. In scaled coordinates its differential costs one inverse noise factor.
-/

public section

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.LiftSource

open Bg Tools LiftFlatScore

noncomputable section

private abbrev Triple (n : ℕ) := Amb n × (Amb n × Amb n)

private def inverseRead {n : ℕ} (q : Triple n) : Amb n × Amb n :=
  (spinProj q.1 q.2.1, spinProj q.1 (shortestRotation q.2.1 q.1 q.2.2))

private theorem smooth_inverseRead {n : ℕ} (q : Triple n)
    (hq : -1 < inner ℝ q.2.1 q.1) :
    ContDiffAt ℝ (⊤ : ENat) inverseRead q := by
  let R : Triple n → Amb n →L[ℝ] Amb n := fun p => shortestRotation p.2.1 p.1
  let S : Set (Triple n) := {p | -1 < inner ℝ p.2.1 p.1}
  have hS : IsOpen S := isOpen_lt continuous_const
    (continuous_snd.fst.inner continuous_fst)
  have hR : ContDiffAt ℝ (⊤ : ENat) R q :=
    (Bg.Shortest.rotation_contDiffOn (a := fun p : Triple n => p.2.1) (b := Prod.fst)
      (contDiff_snd.fst.contDiffOn) contDiff_fst.contDiffOn (fun _ h => h)).contDiffAt
        (hS.mem_nhds hq)
  have hV := contDiffAt_snd.snd (𝕜 := ℝ) (n := (⊤ : ENat)) (x := q)
  have hW := hR.clm_apply hV
  have hproj {f : Triple n → Amb n} (hf : ContDiffAt ℝ (⊤ : ENat) f q) :
      ContDiffAt ℝ (⊤ : ENat) (fun p => spinProj p.1 (f p)) q :=
    hf.sub ((contDiffAt_fst.inner ℝ hf).smul contDiffAt_fst)
  exact (hproj contDiffAt_snd.fst).prodMk (hproj hW)

private theorem inverseRead_deriv {n : ℕ} (e : Sph n) (q v : Amb n × Amb n)
    (hq : -1 < inner ℝ q.1 (e : Amb n)) :
    fderiv ℝ inverseRead (e, q) (0, v) =
      ((↑(jointGraphInverseDifferential e 1 q v).1 : Amb n),
        (↑(jointGraphInverseDifferential e 1 q v).2 : Amb n)) := by
  let J : (Amb n × Amb n) →L[ℝ] Triple n := inr ℝ _ _
  let K : (SpinTangent e × SpinTangent e) →L[ℝ] Amb n × Amb n :=
    ((SpinTangent e).subtypeL.comp (fst ℝ _ _)).prod
      ((SpinTangent e).subtypeL.comp (snd ℝ _ _))
  have h₁ := (smooth_inverseRead (e, q) hq).differentiableAt (by simp)
  have ha : HasFDerivAt (fun z : Amb n × Amb n => ((e : Amb n), z)) J q := by
    exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h₂ := h₁.hasFDerivAt.comp q ha
  have h₃ := K.hasFDerivAt.comp q (hasFDerivAt_jointGraphInverse e 1 q hq)
  have he : inverseRead ∘ Prod.mk (e : Amb n) = K ∘ jointGraphInverse e 1 := by
    funext z
    simp [inverseRead, K, jointGraphInverse, SpinOutput.project_coe]
  rw [he] at h₂
  have hd := h₂.unique h₃
  have hh := DFunLike.congr_fun hd v
  simp only [comp_apply, J, inr_apply, K, prod_apply, Submodule.subtypeL_apply] at hh
  exact hh

/-- A uniform bound on the inverse graph differential and two of its derivatives,
when the pole and the parent make a nonobtuse angle. -/
private theorem compact_inverseRead_jets (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ q : Triple n, ‖q.1‖ ≤ 1 → ‖q.2.1‖ ≤ 1 → ‖q.2.2‖ ≤ 1 →
        0 ≤ inner ℝ q.2.1 q.1 → JetAt 2 (fderiv ℝ inverseRead) q C := by
  let S : Set (Triple n) := Metric.closedBall 0 1 ×ˢ
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
  let K := S ∩ {q : Triple n | 0 ≤ inner ℝ q.2.1 q.1}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hK : IsCompact K := hS.inter_right
    (isClosed_le continuous_const (continuous_snd.fst.inner continuous_fst))
  obtain ⟨C, hC, hjet⟩ := JetAt.compact hK (r := 2) (f := fderiv ℝ inverseRead)
    (fun q hq => by
      have h : 0 ≤ inner ℝ q.2.1 q.1 := hq.2
      have hs : ContDiffAt ℝ (2 + 1) inverseRead q :=
        (smooth_inverseRead q (by linarith)).of_le (by simp)
      exact hs.fderiv_right_succ)
  exact ⟨C, hC, fun q h₁ h₂ h₃ h₄ => hjet q
    ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h₁,
      by simpa [Metric.mem_closedBall, dist_zero_right] using h₂,
      by simpa [Metric.mem_closedBall, dist_zero_right] using h₃⟩, h₄⟩⟩

private theorem inverseRead_scaled {n : ℕ} (e : Sph n) (g : ℝ) (q v : Amb n × Amb n)
    (hq : -1 < inner ℝ q.1 (e : Amb n)) :
    (↑(jointGraphInverseDifferential e g q v).2 : Amb n) =
      g⁻¹ • (fderiv ℝ inverseRead (e, q) (0, v)).2 := by
  rw [inverseRead_deriv e q v hq]
  simp [jointGraphInverseDifferential]

private theorem jetAt_applyCLM {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} {f : E → V →L[ℝ] W} {v : E → V} {p : E} {A B : ℝ}
    (hf : JetAt r f p A) (hv : JetAt r v p B) :
    JetAt r (fun q => f q (v q)) p (2 ^ r * A * B) := by
  let L : (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W := ContinuousLinearMap.id ℝ _
  have hn : ‖L‖ ≤ 1 := norm_id_le
  exact (hf.bilinear hv L).mono (by
    calc
      _ = ‖L‖ * (2 ^ r * A * B) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity [hf.nonneg, hv.nonneg]) hn)

/-- With uniform bounded readout jets, the pulled-back rotation field costs one
inverse noise factor. The size of the site arrays does not enter the estimate. -/
theorem coordField_jet (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (e : Sph n) (g : ℝ)
        (parent : X → Y) (A : Amb n →L[ℝ] Amb n) (P : X → ℝ) (B : Y → ℝ)
        (p : Coords X Y n) (H M : ℝ),
        1 ≤ H → 0 ≤ M → ‖A‖ ≤ 1 → (∀ x, |P x| ≤ M) → (∀ y, |B y| ≤ M) →
        (∀ x, JetAt 2 (fun t => (graphRead e g parent t).1 x) p H) →
        (∀ y, JetAt 2 (fun t => (graphRead e g parent t).2 y) p H) →
        (∀ x, ‖(graphRead e g parent p).1 x‖ ≤ 1) →
        (∀ y, ‖(graphRead e g parent p).2 y‖ ≤ 1 ∧
          0 ≤ inner ℝ ((graphRead e g parent p).2 y) (e : Amb n)) →
        JetAt 2 (coordField e g parent A P B) p (C * H ^ 3 * M * |g|⁻¹) := by
  obtain ⟨C, hC, hjet⟩ := compact_inverseRead_jets n
  refine ⟨8 * C, by linarith, ?_⟩
  intro X Y _ _ e g parent A P B p H M hH hM hA hP hB hq hV hq₀ hV₀
  let Q := graphRead e g parent
  let J := physicalField A P B
  let V := J ∘ Q
  have hfine (x : X) : JetAt 2 (fun t => (V t).1 x) p (H * M) := by
    have h := ((hq x).map A).smul (P x)
    exact h.mono (by
      rw [Real.norm_eq_abs]
      calc
        _ ≤ M * (1 * H) := mul_le_mul (hP x) (mul_le_mul_of_nonneg_right hA
          (zero_le_one.trans hH)) (by positivity) hM
        _ = _ := by ring)
  have hout (y : Y) : JetAt 2 (fun t => (V t).2 y) p (H * M) := by
    have h := ((hV y).map A).smul (B y)
    exact h.mono (by
      rw [Real.norm_eq_abs]
      calc
        _ ≤ M * (1 * H) := mul_le_mul (hB y) (mul_le_mul_of_nonneg_right hA
          (zero_le_one.trans hH)) (by positivity) hM
        _ = _ := by ring)
  let K := 8 * C * H ^ 3 * M * |g|⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity [zero_le_one.trans hC, zero_le_one.trans hH]
  have hproj (j : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact PiLp.norm_apply_le u j
  have hcoordOut (i : Y × Fin n) :
      JetAt 2 (fun t => (coordField e g parent A P B t).1 i) p K := by
    let L : Amb n →L[ℝ] ℝ := (EuclideanSpace.proj i.2).comp (projection e)
    have hn : ‖L‖ ≤ 1 := (opNorm_comp_le _ _).trans (by
      exact (mul_le_mul (hproj i.2) (projection_norm e) (norm_nonneg _) zero_le_one).trans_eq
        (by norm_num))
    have h := ((hout i.1).map L).smul g⁻¹
    refine (h.congr (Eventually.of_forall fun t => ?_)).mono ?_
    · simp [coordField, V, J, Q, L, physicalField, SpinOutput.project_coe, projection_apply]
    · rw [Real.norm_eq_abs, abs_inv]
      calc
        _ ≤ |g|⁻¹ * (1 * (H * M)) := by gcongr
        _ ≤ K := by
          have hHC : H ≤ 8 * C * H ^ 3 := by
            calc
              H ≤ H ^ 3 := le_self_pow₀ hH (by decide)
              _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
          dsimp [K]
          calc
            _ = H * M * |g|⁻¹ := by ring
            _ ≤ _ := by gcongr
  have hcoordIn (i : X × Fin n) :
      JetAt 2 (fun t => (coordField e g parent A P B t).2 i) p K := by
    let q : Coords X Y n → Triple n := fun t => (e, (Q t).2 (parent i.1), (Q t).1 i.1)
    let v : Coords X Y n → Triple n := fun t => (0, (V t).2 (parent i.1), (V t).1 i.1)
    have hqj : JetAt 2 q p H := by
      have h := (JetAt.const 2 (e : Amb n) p).pair
        ((hV (parent i.1)).pair (hq i.1))
      simpa [q, Q, max_eq_right hH] using h
    have hvj : JetAt 2 v p (H * M) := by
      have h := (JetAt.const 2 (0 : Amb n) p).pair
        ((hout (parent i.1)).pair (hfine i.1))
      simpa [v, max_eq_right (show 0 ≤ H * M by positivity)] using h
    have hjet' := hjet (q p) (by simp [q]) (hV₀ (parent i.1)).1
      (hq₀ i.1) (hV₀ (parent i.1)).2
    have hcomp := hqj.comp hjet'
    have happ := jetAt_applyCLM hcomp hvj
    rw [max_eq_right hH] at happ
    let L : Amb n × Amb n →L[ℝ] ℝ := (EuclideanSpace.proj i.2).comp (snd ℝ _ _)
    have hsnd : ‖snd ℝ (Amb n) (Amb n)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x
    have hn : ‖L‖ ≤ 1 := (opNorm_comp_le _ _).trans (by
      exact (mul_le_mul (hproj i.2) hsnd (norm_nonneg _) zero_le_one).trans_eq
        (by norm_num))
    have h := (happ.map L).smul g⁻¹
    have hnear : ∀ᶠ t in 𝓝 p, -1 < inner ℝ ((Q t).2 (parent i.1)) (e : Amb n) := by
      have hc := (hV (parent i.1)).smooth.continuousAt.inner (𝕜 := ℝ)
        (continuousAt_const (y := (e : Amb n)))
      exact continuousAt_const.eventually_lt hc
        (show -1 < inner ℝ ((Q p).2 (parent i.1)) (e : Amb n) from
        (by linarith [(hV₀ (parent i.1)).2]))
    refine (h.congr (hnear.mono fun t ht => ?_)).mono ?_
    · change (↑(jointGraphInverseDifferential e g ((Q t).2 (parent i.1), (Q t).1 i.1)
        ((V t).2 (parent i.1), (V t).1 i.1)).2 : Amb n) i.2 = _
      rw [inverseRead_scaled _ _ _ _ ht]
      rfl
    · rw [Real.norm_eq_abs, abs_inv]
      calc
        _ ≤ |g|⁻¹ * (1 * (2 ^ 2 * ((Nat.factorial 2 : ℝ) * C * H ^ 2) * (H * M))) := by gcongr
        _ = K := by dsimp [K]; norm_num; ring
  have hOut := SpinAuxPotential.jet_pi hK hcoordOut
  have hIn := SpinAuxPotential.jet_pi hK hcoordIn
  simpa only [max_self] using hOut.pair hIn

end
end SigmaModel.LiftSource


