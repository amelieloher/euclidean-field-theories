module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.SpecificHeat.Kernels
public import Phi44Eps.Statements.S9.Transfer
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S1314.SpecificHeat.Expansion
import Phi44Eps.Proofs.S1314.SpecificHeat.HeatRow
import Phi44Eps.Proofs.S1314.SpecificHeat.JetAlgebra
import Phi44Eps.Proofs.S1314.SpecificHeat.LinearPart
import Phi44Eps.Proofs.S1314.SpecificHeat.Positivity

/-!
# The derivative in the mass along the kernel `w_R`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5381–5400). By Lemma 14.3 the function `T_R = -∂_λ log Z_R` is `θ_{R_*,R}(ϑ_R F_{R_*,R} + U_R)` with `[U_R]_{1,R} ≤ C (R_*/R)^c`, up to a constant that depends on `R_*`. By Proposition
14.2 the derivative `∂F(h)[w_R]` is `⟨v,h⟩` up to an error of the order `g_R`. Here `v ≥ 0` has the sum `χ_R` and small tails (`IsLinearRow`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open LinearLoss

/-- The properties of the linear part `v = ∂²F(0)[w_R,·]`: it is nonnegative, has the sum `χ_R`, and its sum over `|y| > PΛR` is at most `C R^α/Λ`. -/
structure IsLinearRow (P C ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (v : Field) : Prop where
  nonneg : ∀ y, 0 ≤ v y
  hasSum : HasSum v (cutChi ε g lam R)
  tail : ∀ L : ℝ, 1 ≤ L → ∀ s : Finset Site, (∀ y ∈ s, P * L * R < siteNorm y) → ∑ y ∈ s, v y ≤ C * R ^ alphaExp ε / L

/-- `∂T_R(k)[w_R]`, `T_R = -∂_λ log Z_R`. -/
@[expose] noncomputable def massRow (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (k : Field) : ℝ := jetSeries (massJet ε g lam R) k ![halfKernel R]

/-- **The bounds of `∂T_R(h)[w_R]`**, with `τ = θ_R[T_R]/θ_{R_*,R}`. The constants `c`, `C` and `P` are chosen before `δ`, `g_w` and `R_*`, but not `M`. -/
theorem exists_massRow (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.MassJetAtStart.Stmt) (h4 : Phi44Eps.ResponseAtSources.Stmt) :
    ∀ᶠ Cw : ℝ in atTop, ∃ P c C : ℝ, 0 < P ∧ 0 < c ∧ 0 ≤ C ∧ ForStaticConstants Cw fun K => ∃ M : ℝ, 1 ≤ M ∧ ∃ εstar > (0 : ℝ),
      ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R R₁ : ℝ, K.Rstar ≤ R → R < R₁ → WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
        |jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar| ≤ C * M ∧
        ∃ v : Field, IsLinearRow P C ε g lam R v ∧ ∀ f : Space → ℝ, IsC2Source f →
          |massRow ε g lam R (unitSource ε R f)| ≤ C * M * response ε g lam R K.Rstar * R ^ (-((3 - alphaExp ε) / 2)) * (1 + c2Amplitude f 0) ^ 40 ∧
          Summable (fun y => unitSource ε R f y * v y) ∧
          |massRow ε g lam R (unitSource ε R f) - response ε g lam R K.Rstar * (jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar) * ∑' y, unitSource ε R f y * v y| ≤
            response ε g lam R K.Rstar * R ^ (-((3 - alphaExp ε) / 2)) *
              (|jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar| * C * runningCoupling ε g lam R + C * M * (K.Rstar / R) ^ c) * (1 + c2Amplitude f 0) ^ 122 := by
  obtain ⟨Ch, hCh, hprof⟩ := exists_halfKernel_profile
  obtain ⟨K₁, hK₁, first⟩ := exists_first_order
  obtain ⟨K₂, hK₂, second⟩ := exists_second_order
  obtain ⟨P, K₃, hP, hK₃, tail⟩ := exists_tail_le
  filter_upwards [h1, h2, h3, h4, GrowthRate.exists_response] with Cw h1 h2 h3 h4 h5
  obtain ⟨c, C₁, hc, h1⟩ := h1
  obtain ⟨C₄, h4⟩ := h4
  obtain ⟨_, _, _, h5⟩ := h5
  set D₁ := max C₁ 0 with hD₁
  set D₄ := max C₄ 0 with hD₄
  have hD₁0 : 0 ≤ D₁ := le_max_right _ _
  have hD₄0 : 0 ≤ D₄ := le_max_right _ _
  refine ⟨P, c, D₁ + K₃ * Ch * D₄ + K₂ * Ch * D₄ + K₁ * Ch * D₁ + K₁ * Ch * (D₁ * D₄ + D₁), hP, hc, by positivity,
    (((h1.and h2).and (h3.and h4)).and (h5.and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 2))).mono ?_⟩
  rintro K - ⟨⟨⟨⟨e₁, he₁, h1⟩, e₂, he₂, h2⟩, ⟨M₀, e₃, he₃, h3⟩, e₄, he₄, h4⟩, ⟨e₅, he₅, h5⟩, -, -, hK2⟩
  have hM : 1 ≤ max 1 M₀ := le_max_left _ _
  set M := max 1 M₀ with hMdef
  have hM0 : 0 < M := one_pos.trans_le hM
  refine ⟨M, hM, min (min (min e₁ e₂) (min e₃ e₄)) (min e₅ (1 / 5)), by positivity, fun ε h0 hε g lam hg R R₁ hR hR₁ hw => ?_⟩
  simp only [lt_min_iff] at hε
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, hε.2.2.le⟩
  have hR2 : 2 ≤ R := hK2.trans hR
  have hR0 : 0 < R := by linarith
  have hKR : 0 < K.Rstar := by linarith
  have hmem : R ∈ Set.Ico K.Rstar R₁ := ⟨hR, hR₁⟩
  obtain ⟨s1, s2, s3⟩ := h2 ε h0 hε.1.1.2 g lam hg K.Rstar R₁ le_rfl (hR.trans_lt hR₁) hw
  obtain ⟨-, hθ, s4, s5, s6, -⟩ := s3 R hmem
  obtain ⟨m1, -⟩ := h3 ε h0 hε.1.2.1 g lam hg (hw K.Rstar ⟨le_rfl, hR.trans_lt hR₁⟩)
  obtain ⟨q1, q2⟩ := h4 ε h0 hε.1.2.2 g lam hg K.Rstar R R₁ le_rfl hR hR₁ hw
  obtain ⟨-, hgR, hχ, -⟩ := h5 ε h0 hε.2.1 g lam hg K.Rstar R le_rfl hR fun x hx => hw x ⟨hx.1, hx.2.trans_lt hR₁⟩
  set θ := response ε g lam R K.Rstar with hθdef
  set τ := jetResponse ε g lam R (massJet ε g lam R) / θ with hτ
  set F := responseJet ε g lam R K.Rstar with hF
  set T := massJet ε g lam R with hT
  -- the loss of memory, for `T/M`
  obtain ⟨k1, -⟩ := h1 ε h0 hε.1.1.1 g lam hg K.Rstar R₁ le_rfl (hR.trans_lt hR₁) hw _ (GrowthRate.isSourceSolution_mul s2 le_rfl M⁻¹)
    (fun j hj => by
      rw [GrowthRate.jetNorm_mul, abs_of_pos (inv_pos.2 hM0)]
      refine (mul_le_mul_right (m1 j hj) _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_pos.2 hM0).le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ hM0, mul_one]
      exact le_max_right _ _) (fun ρ => jetResponse ε g lam ρ (fun l h q => M⁻¹ * massJet ε g lam ρ l h q) / response ε g lam ρ K.Rstar) fun _ => rfl
  obtain ⟨-, k2, k3⟩ := k1 R hmem
  simp only [GrowthRate.jetResponse_mul, ← hT, ← hθdef, ← hF] at k2 k3
  have eτ : M⁻¹ * jetResponse ε g lam R T / θ = M⁻¹ * τ := by rw [hτ, mul_div_assoc]
  rw [eτ] at k2 k3
  have hτM : |τ| ≤ D₁ * M := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0] at k3
    rw [mul_comm]
    exact k3.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hM0.le)
  -- the jets
  have H1 : IsGoodJet ε R (fun l h q => θ⁻¹ * insertionJet ε g lam R K.Rstar l h q) := isGoodJet_of_solution (GrowthRate.isSourceSolution_mul s1 le_rfl θ⁻¹) (by linarith) hmem
  have eF : (fun l h q => θ⁻¹ * insertionJet ε g lam R K.Rstar l h q) = F := by
    funext l h q
    rw [hF, responseJet, div_eq_inv_mul]
  have HF : IsGoodJet ε R F := eF ▸ H1
  have HFe : IsEvenJet F := eF ▸ (GrowthRate.isSourceSolution_mul s1 le_rfl θ⁻¹).even R hmem
  have HFi : IsInvariantJet F := eF ▸ (GrowthRate.isSourceSolution_mul s1 le_rfl θ⁻¹).invariant R hmem
  have HT : IsGoodJet ε R T := isGoodJet_of_solution s2 (by linarith) hmem
  have HU : IsGoodJet ε R fun l h q => (M⁻¹ / θ) * T l h q - (M⁻¹ * τ) * F l h q := isGoodJet_sub HT HF _ _
  obtain ⟨u, hu, huw, huj⟩ := hprof ε hε5 R hR2
  set ρ := R ^ (-((3 - alphaExp ε) / 2)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hR0 _
  have hB : 0 ≤ Ch * ρ := by positivity
  have hcR : 0 ≤ (K.Rstar / R) ^ c := Real.rpow_nonneg (by positivity) _
  -- the linear part
  have hv0 : ∀ y, 0 ≤ linPart F (halfKernel R) y := linPart_nonneg (fun a b => responseJet_nonneg hε5 hg hR0 hKR hθ a b) (halfKernel_nonneg R)
  have hsum : HasSum (fun x : Site => F 2 0 ![Pi.single 0 1, Pi.single x 1]) (cutChi ε g lam R) := by
    have a1 : Summable fun x : Site => F 2 0 ![Pi.single 0 1, Pi.single x 1] := s4.div_const θ
    have a2 : (cutChi ε g lam R)⁻¹ * ∑' x : Site, F 2 0 ![Pi.single 0 1, Pi.single x 1] = 1 := s5
    rw [inv_mul_eq_one₀ hχ.ne'] at a2
    rw [a2]
    exact a1.hasSum
  have hw1 : HasSum (halfKernel R) 1 := Kernels.hasSum_heatKernel (by positivity)
  have hlin := hasSum_linPart_one hε5 HF hu hB huj (pair_shift HFi) hsum (huw ▸ hw1)
  have hn2 : jetNorm ε R F 2 ≤ ENNReal.ofReal D₄ := (q1 2 (by norm_num)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hn1 : jetNorm ε R F 1 ≤ ENNReal.ofReal D₄ := (q1 1 (by norm_num)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hn3 : jetNorm ε R F 3 ≤ ENNReal.ofReal (D₄ * runningCoupling ε g lam R) :=
    (le_self_add.trans q2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hgR.le))
  have hnU : jetNorm ε R (fun l h q => (M⁻¹ / θ) * T l h q - (M⁻¹ * τ) * F l h q) 1 ≤ ENNReal.ofReal (D₁ * (K.Rstar / R) ^ c) := by
    have e : (fun l h q => (M⁻¹ / θ) * T l h q - (M⁻¹ * τ) * F l h q : SourceJet) = fun l h q => M⁻¹ * T l h q / θ - M⁻¹ * τ * F l h q := by
      funext l h q
      ring
    rw [e]
    exact (k2 1 (by norm_num)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hcR))
  set E := D₁ + K₃ * Ch * D₄ + K₂ * Ch * D₄ + K₁ * Ch * D₁ + K₁ * Ch * (D₁ * D₄ + D₁) with hE
  have p1 : 0 ≤ K₃ * Ch * D₄ := by positivity
  have p2 : 0 ≤ K₂ * Ch * D₄ := by positivity
  have p3 : 0 ≤ K₁ * Ch * D₁ := by positivity
  have p4 : 0 ≤ K₁ * Ch * (D₁ * D₄ + D₁) := by positivity
  refine ⟨hτM.trans (mul_le_mul_of_nonneg_right (by linarith) hM0.le), linPart F (halfKernel R), ⟨hv0, huw ▸ hlin, fun L hL s hs => ?_⟩, fun f hf => ?_⟩
  · have a := tail hε5 HF hu hB hD₄0 huj hn2 (by rw [huw]; exact hv0) L hL s hs
    rw [huw] at a
    refine a.trans (div_le_div_of_nonneg_right ?_ (by linarith))
    have e : ρ * R ^ ((3 + alphaExp ε) / 2) = R ^ alphaExp ε := by
      rw [hρ, ← Real.rpow_add hR0]
      congr 1
      ring
    calc K₃ * (Ch * ρ) * D₄ * R ^ ((3 + alphaExp ε) / 2) = K₃ * Ch * D₄ * R ^ alphaExp ε := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR0.le _)
  · have hA : 0 ≤ c2Amplitude f 0 := BackPath.c2Amplitude_nonneg f 0
    obtain ⟨a1, a2⟩ := first hε5 HF hf hu hB hD₄0 huj hn1
    obtain ⟨b1, b2⟩ := first hε5 HU hf hu hB (by positivity) huj hnU
    obtain ⟨-, d2⟩ := second hε5 HF (order_one_zero HFe) hf hu hB (by positivity) huj hn3
    have hlk := hasSum_linPart hε5 HF hu hB huj (Transfer.isSource_unitSource (ε := ε) HF.one_le hf)
    rw [huw] at a1 a2 b1 b2 d2 hlk
    -- the decomposition
    have dec : massRow ε g lam R (unitSource ε R f) = θ * (τ * jetSeries F (unitSource ε R f) ![halfKernel R] +
        M * jetSeries (fun l h q => (M⁻¹ / θ) * T l h q - (M⁻¹ * τ) * F l h q) (unitSource ε R f) ![halfKernel R]) := by
      rw [massRow, ← hT, jetSeries, jetSeries, jetSeries, ← tsum_mul_left, ← tsum_mul_left, ← (a1.mul_left τ).tsum_add (b1.mul_left M), ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      simp only [jetTerm]
      field_simp
      ring
    set X := jetSeries F (unitSource ε R f) ![halfKernel R]
    set Y := jetSeries (fun l h q => (M⁻¹ / θ) * T l h q - (M⁻¹ * τ) * F l h q) (unitSource ε R f) ![halfKernel R]
    set Z := jetSeries F 0 ![halfKernel R, unitSource ε R f]
    set W := 1 + c2Amplitude f 0 with hWdef
    have hW : 1 ≤ W := by linarith
    generalize hgdef : runningCoupling ε g lam R = G at *
    generalize hxdef : (K.Rstar / R) ^ c = x at *
    have hx1 : x ≤ 1 := by
      rw [← hxdef]
      exact Real.rpow_le_one (by positivity) (by rwa [div_le_one hR0]) hc.le
    have hW40 : 0 ≤ W ^ 40 := by positivity
    have hW122 : W ^ 40 ≤ W ^ 122 := pow_le_pow_right₀ hW (by norm_num)
    generalize W ^ 40 = V at *
    generalize W ^ 122 = V' at *
    have hV' : 0 ≤ V' := hW40.trans hW122
    refine ⟨?_, by simpa [mul_comm] using hlk.summable, ?_⟩
    · rw [dec, abs_mul, abs_of_pos hθ]
      have t1 : |τ * X + M * Y| ≤ D₁ * M * (K₁ * (Ch * ρ) * D₄ * V) + M * (K₁ * (Ch * ρ) * (D₁ * x) * V) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul hτM a2 (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_of_pos hM0]
          exact mul_le_mul_of_nonneg_left b2 hM0.le
      have t2 : D₁ * M * (K₁ * (Ch * ρ) * D₄ * V) + M * (K₁ * (Ch * ρ) * (D₁ * x) * V) ≤ E * M * ρ * V := by
        have t3 : M * (K₁ * (Ch * ρ) * (D₁ * x) * V) ≤ M * (K₁ * (Ch * ρ) * (D₁ * 1) * V) := by gcongr
        calc _ ≤ D₁ * M * (K₁ * (Ch * ρ) * D₄ * V) + M * (K₁ * (Ch * ρ) * (D₁ * 1) * V) := by linarith
          _ = K₁ * Ch * (D₁ * D₄ + D₁) * (M * ρ * V) := by ring
          _ ≤ E * (M * ρ * V) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      calc θ * |τ * X + M * Y| ≤ θ * (E * M * ρ * V) := mul_le_mul_of_nonneg_left (t1.trans t2) hθ.le
        _ = _ := by ring
    · rw [hlk.tsum_eq, dec, show θ * (τ * X + M * Y) - θ * τ * Z = θ * (τ * (X - Z) + M * Y) from by ring, abs_mul, abs_of_pos hθ]
      have t1 : |τ * (X - Z) + M * Y| ≤ |τ| * (K₂ * (Ch * ρ) * (D₄ * G) * V') + M * (K₁ * (Ch * ρ) * (D₁ * x) * V) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left d2 (abs_nonneg _)
        · rw [abs_mul, abs_of_pos hM0]
          exact mul_le_mul_of_nonneg_left b2 hM0.le
      have t2 : |τ| * (K₂ * (Ch * ρ) * (D₄ * G) * V') ≤ ρ * (|τ| * E * G) * V' := by
        calc _ = K₂ * Ch * D₄ * (|τ| * ρ * G * V') := by ring
          _ ≤ E * (|τ| * ρ * G * V') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      have t3 : M * (K₁ * (Ch * ρ) * (D₁ * x) * V) ≤ ρ * (E * M * x) * V' := by
        calc _ = K₁ * Ch * D₁ * (M * ρ * x * V) := by ring
          _ ≤ E * (M * ρ * x * V') := mul_le_mul (by linarith) (by gcongr) (by positivity) (by linarith)
          _ = _ := by ring
      calc θ * |τ * (X - Z) + M * Y| ≤ θ * (ρ * (|τ| * E * G) * V' + ρ * (E * M * x) * V') := mul_le_mul_of_nonneg_left (t1.trans (add_le_add t2 t3)) hθ.le
        _ = _ := by ring

end Phi44Eps.Proofs.SpecificHeat
