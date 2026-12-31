module

public import SigmaModel.Proofs.Step.Orbit.SampleLinearization
public import SigmaModel.Proofs.Step.Orbit.RelativePath
public import SigmaModel.Proofs.Exp.TransferBound.Transport

/-! High-derivative composition on a short sampled orbit (L1831–L1835, L1866–L1868). -/

public section

namespace SigmaModel.Orbit

open Filter LiftFlatScore
open scoped Topology

/-- The relative prediction controls high derivatives of the sampled old term. The
second-order nonlinear errors are absorbed in the highest power of the geometric scale. -/
theorem high_sample_budget (n r : ℕ) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧
    ∀ {D G 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [AddCommGroup G]
      [RCLike 𝕜] (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (q p e : D → Config G n) (e₀ : Sph n)
      (noise : G → Amb n) (u N a A : ℝ),
      0 < u → u ≤ 1 → 0 < a → a ≤ 1 → A ≤ δ →
      K * A ^ 2 ≤ u * a ^ r / 4 →
      T.IsTermAt r u x Q E f N → (∀ b ∈ E, ‖T.diff (q 0) b‖ < 4 * u) →
      let w := fun y => min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
      (∀ y ∈ T.sites E,
        LiftFlatScore.JetAt r (fun t => (p t y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (e t y : Amb n) - e₀) 0 A ∧ ‖noise y‖ ≤ A ∧
        (fun t => (q t y : Amb n)) =ᶠ[𝓝 0] fun t =>
          (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + noise y)) : Amb n)) →
      (∀ y ∈ T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t => (p t y : Amb n) - p t x) 0‖ ≤ w y * a ^ j / 4) →
      ContDiffAt ℝ r (fun t => f (q t)) 0 ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun t => f (q t)) 0‖ ≤ C * N * a ^ j := by
  obtain ⟨δ, J, hδ, hJ, hlin⟩ := sample_linearization r
  obtain ⟨C, R, hC, hR, hpath⟩ := relative_path_budget n r
  let B := 2 + J
  let K := 2 * J + 2 * R * B ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min δ B⁻¹, C, K, lt_min hδ (inv_pos.mpr hB), hC, hK, ?_⟩
  intro D G 𝕜 _ _ _ _ T x Q E f q p e e₀ noise u N a A
    hu hu1 ha ha1 hA hsmall hf hq w hfields hpred
  have hx : x ∈ T.sites E := hf.supp.1
  have hA0 : 0 ≤ A := (hfields x hx).1.nonneg
  have hAb : B * A ≤ 1 := by
    have hAb' : A ≤ 1 / B := by simpa only [one_div] using hA.trans (min_le_right _ _)
    have h := (le_div_iff₀ hB).mp hAb'
    linarith
  have hA1 : A ≤ 1 := by
    dsimp [B] at hAb
    nlinarith
  let err (y : G) (t : D) := (q t y : Amb n) - p t y - tang (e₀ : Amb n) (noise y)
  have herr (y : G) (hy : y ∈ T.sites E) :
      LiftFlatScore.JetAt r (err y) 0 (J * A ^ 2) := by
    obtain ⟨hp, he, hn, hq⟩ := hfields y hy
    have h := hlin (fun t => e t y) (fun t => p t y) e₀ (noise y) 0 A
      (hA.trans (min_le_left _ _)) he hp hn
    exact h.congr (by
      filter_upwards [hq] with t ht
      dsimp [err]
      rw [ht])
  have hqclose (y : G) (hy : y ∈ T.sites E) :
      LiftFlatScore.JetAt r (fun t => (q t y : Amb n) - e₀) 0 (B * A) := by
    have hn : ‖tang (e₀ : Amb n) (noise y)‖ ≤ A :=
      (DensityTransferBound.tang_norm_le e₀ (noise y)).trans (hfields y hy).2.2.1
    have heq : (fun t => (q t y : Amb n) - e₀) =
        fun t => ((p t y : Amb n) - e₀) + tang (e₀ : Amb n) (noise y) + err y t := by
      funext t
      dsimp [err]
      abel
    rw [heq]
    refine (((hfields y hy).1.add (LiftFlatScore.JetAt.const _ _ _)).add
      (herr y hy)).mono ?_
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA0 hA1) hJ.le]
  have hrel (y : G) (hy : y ∈ T.sites E) :
      LiftFlatScore.JetAt r (fun t => (q t y : Amb n) - q t x) 0 (2 * (B * A)) := by
    have heq : (fun t => (q t y : Amb n) - q t x) =
        fun t => ((q t y : Amb n) - e₀) - ((q t x : Amb n) - e₀) := by
      funext t
      abel
    rw [heq]
    exact ((hqclose y hy).sub (hqclose x hx)).mono (by ring_nf; exact le_rfl)
  have hw (y : G) : u ≤ w y := by
    dsimp [w]
    exact le_min hu1 (le_mul_of_one_le_right hu.le
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hscale (y : G) (j : ℕ) (hj : j ≤ r) :
      u * a ^ r / 4 ≤ w y * a ^ j / 4 := by
    exact div_le_div_of_nonneg_right (mul_le_mul (hw y)
      (pow_le_pow_of_le_one ha.le ha1 hj) (by positivity) (hu.le.trans (hw y))) (by norm_num)
  apply hpath T x Q E f q e₀ u N a (B * A) (2 * (B * A)) hu ha hAb hf hq
    (hqclose x hx) hrel
  · intro y hy j hj hjp
    let d := fun t => (p t y : Amb n) - p t x
    let c := tang (e₀ : Amb n) (noise y) - tang (e₀ : Amb n) (noise x)
    have heq : (fun t => (q t y : Amb n) - q t x) =
        d + (err y - err x) + fun _ => c := by
      funext t
      simp only [d, c, err, Pi.add_apply, Pi.sub_apply]
      abel
    have hd : ContDiffAt ℝ j d 0 := ((hfields y hy).1.smooth.sub
      (hfields x hx).1.smooth).of_le (by exact_mod_cast hj) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by dsimp [d]; abel)
    have hE := (herr y hy).sub (herr x hx)
    rw [heq]
    change ‖iteratedFDeriv ℝ j (fun t => (d t + (err y t - err x t)) + c) 0‖ ≤ _
    have hs : ContDiffAt ℝ j (fun t => d t + (err y t - err x t)) 0 :=
      hd.add (hE.smooth.of_le (by exact_mod_cast hj))
    have hc : ContDiffAt ℝ j (fun _ : D => c) 0 := contDiffAt_const
    have hder := iteratedFDeriv_add_apply hs hc
    change iteratedFDeriv ℝ j (fun t => d t + (err y t - err x t) + c) 0 = _ at hder
    rw [hder, iteratedFDeriv_const_of_ne hjp.ne', Pi.zero_apply, add_zero]
    have hder' := iteratedFDeriv_add_apply hd (hE.smooth.of_le (by exact_mod_cast hj))
    change iteratedFDeriv ℝ j (fun t => d t + (err y t - err x t)) 0 = _ at hder'
    rw [hder']
    refine (norm_add_le _ _).trans ((add_le_add (hpred y hy j hj hjp)
      (hE.norm_le j hj)).trans ?_)
    have hJsmall : J * A ^ 2 + J * A ^ 2 ≤ u * a ^ r / 4 := by
      dsimp [K] at hsmall
      nlinarith [mul_nonneg (mul_nonneg hR.le (sq_nonneg B)) (sq_nonneg A)]
    have h1 := hJsmall.trans (hscale y j hj)
    linarith
  · intro y hy j hj hjp
    have h1 : R * (B * A) * (2 * (B * A)) ≤ K * A ^ 2 := by
      dsimp [K]
      nlinarith [mul_nonneg hJ.le (sq_nonneg A)]
    have h2 := h1.trans (hsmall.trans (hscale y j hj))
    linarith [show 0 ≤ w y * a ^ j by positivity]

end SigmaModel.Orbit
