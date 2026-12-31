module

public import SigmaModel.Proofs.Step.WindowRetained.UniformBasic
public import SigmaModel.Proofs.Step.WindowRetained.PlaneGaussianInputs
public import SigmaModel.Proofs.Step.WindowRetained.PhysicalScaleRead
public import SigmaModel.Proofs.Step.WindowRetained.CutoffScaleRead
public import SigmaModel.Proofs.Step.WindowRetained.ExtendedSpinScale
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! A common polynomial tail scale on the padded Gaussian region,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux

theorem uniform_tail_scale (n : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ U : ℝ → ℝ, (∀ K ≥ 1, 1 ≤ U K) ∧
      ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ), 1 ≤ K → 100 ≤ J →
        X₀.IsLarge s J → RetainedBasic n X₀ K → PlaneGaussianInputs n X₀ K →
        let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
        ∀ Y, let B := paddedRegion X Y
        ∀ Z : X.free B ∅ × Fin n → ℝ,
        let T := U K*X₀.big^64*X₀.b*(1+‖Z‖)
        PhysicalTermScale X B T ∧ CutoffPathScale X T (X₀.u^2/4) ∧
        C ≤ T ∧ K ≤ T ∧ ‖Z‖ ≤ T ∧
        ∀ (V : Config Lattice n) (m : ℕ) (A : Fin m → Lattice → Skew n), m ≤ 8 →
          (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
            X₀.u'*(1+(Periods.plane.graphDist x Y:ℝ))^8*‖v‖) →
          ∀ y, LiftFlatScore.JetAt 8 (fun z =>
            (constantExtension (Periods.plane.ball X₀.M' Y) Y (rotateSpins A z V) y : Amb n))
            0 T := by
  obtain ⟨D,hD,hd⟩ := extended_spin_scale n
  let U (K : ℝ) := 65540+C+D*3^64+2*K+Real.exp 1*K+(n:ℝ)+2+1125*(20*K+1)^2
  have hU (K : ℝ) (hK : 1 ≤ K) : 65540 ≤ U K := by
    dsimp [U]
    linarith [show 0 ≤ D*3^64 by positivity,show 0 ≤ Real.exp 1*K by positivity,
      Nat.cast_nonneg (α := ℝ) n,show 0 ≤ 1125*(20*K+1)^2 by positivity]
  refine ⟨U,fun K hK => (by norm_num : (1:ℝ) ≤ 65540).trans (hU K hK),?_⟩
  intro X₀ K J s hK hJ hX hb hG X Y B Z T
  have hU' : 1 ≤ U K := (by norm_num : (1:ℝ) ≤ 65540).trans (hU K hK)
  have hbig := hX.normal.big
  have hstrength := hX.normal.strength
  have hT : U K ≤ T := by
    dsimp [T]
    exact ((le_mul_of_one_le_right (zero_le_one.trans hU') (one_le_pow₀ hbig)).trans
      (le_mul_of_one_le_right (by positivity) hstrength)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg Z]))
  have hbase : 1 ≤ U K*X₀.big^64 := one_le_mul_of_one_le_of_one_le hU' (one_le_pow₀ hbig)
  have hbase' : U K*X₀.big^64 ≤ T := by
    dsimp only [T]
    exact (le_mul_of_one_le_right (zero_le_one.trans hbase) hstrength).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg Z]))
  have hM : 1 ≤ X₀.M := by exact_mod_cast (show (1:ℝ) ≤ X₀.M by linarith [hX.range.1])
  have hMbig : (X₀.M:ℝ) ≤ X₀.big := by unfold StepData.big; linarith [hX.one_le_p]
  have hM'big : (X₀.M':ℝ) ≤ X₀.big := (by exact_mod_cast hX.ratioM.1 :
    (X₀.M':ℝ) ≤ X₀.M).trans hMbig
  obtain ⟨Ag,hAg⟩ := hb.plane.grid
  have hU0 : 0 ≤ D*3^64 := by positivity
  have hU1 : 0 ≤ Real.exp 1*K := by positivity
  have hU2 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hU3 : 0 ≤ 1125*(20*K+1)^2 := by positivity
  have hcard := regional_counts X rfl hAg.lawful hM hX.ratioM.1 X₀.g.side (Or.inl rfl) Y
  have hcard' : RegionalCounts X B T := by
    apply RegionalCounts.mono X hcard
    calc
      _ ≤ 1125*(20*K+1)^2*X₀.big^2 := by
        have h₁ : 14*(X₀.M:ℝ)+1 ≤ 15*X₀.big := by linarith
        have h₂ : 20*(X₀.g.side:ℝ)+1 ≤ 20*K+1 := by linarith [hb.plane.sideUpper]
        calc
          _ ≤ 5*(20*K+1)^2*(15*X₀.big)^2 := by gcongr; exact h₁
          _ = _ := by ring
      _ ≤ U K*X₀.big^64 := by
        exact mul_le_mul (by dsimp [U]; linarith) (pow_le_pow_right₀ hbig (by decide))
          (by positivity) (zero_le_one.trans hU')
      _ ≤ T := hbase'
  have hK₂ : 2*K ≤ U K := by dsimp [U]; linarith
  have hq : Real.exp 1*K ≤ U K := by dsimp [U]; linarith
  have hn : 2+(n:ℝ) ≤ U K := by dsimp [U]; linarith
  have hCT : C ≤ T := (show C ≤ U K by dsimp [U]; linarith).trans hT
  have hbT : 16*X₀.b ≤ T := by
    calc
      _ ≤ U K*X₀.big^64*X₀.b := by
        apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hstrength)
        exact ((by norm_num : (16:ℝ) ≤ 65540).trans (hU K hK)).trans
          (le_mul_of_one_le_right (zero_le_one.trans hU') (one_le_pow₀ hbig))
      _ ≤ T := by
        dsimp only [T]
        exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg Z])
  have hZT : ‖Z‖ ≤ T := by
    have hbase : 1 ≤ U K*X₀.big^64*X₀.b :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU' (one_le_pow₀ hbig))
          hstrength
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_mul_of_one_le_left (by positivity) hbase)
  obtain ⟨he,he₁,_,_⟩ := eps_properties X₀ hstrength
  refine ⟨physical_scale_read X₀ B K T hb.plane hK hb.short
    (hb.kinetic.trans (by linarith)) hb.range (hG.entry B) hstrength (by linarith)
    ⟨he.le,he₁⟩ ((hU K hK).trans hT) (hK₂.trans hT) (hq.trans hT) (hn.trans hT) hcard',
    cutoff_scale_read X₀ hX hb.chart hG.cap hbT,hCT,
    (show K ≤ 2*K by linarith).trans (hK₂.trans hT),hZT,?_⟩
  intro V m A hm hA y
  have hu : 0 ≤ X₀.u' := hX.ratioU.1.le.trans hX.ratioU.2.1
  apply (hd X₀ Y V m A hm hu (hG.threshold.trans (by norm_num)) hA y).mono
  calc
    _ ≤ D*(3*X₀.big)^64 := by gcongr; linarith
    _ = D*3^64*X₀.big^64 := by rw [mul_pow,mul_assoc]
    _ ≤ U K*X₀.big^64 := by gcongr; dsimp [U]; linarith
    _ ≤ T := hbase'

end SigmaModel.WindowRetained
