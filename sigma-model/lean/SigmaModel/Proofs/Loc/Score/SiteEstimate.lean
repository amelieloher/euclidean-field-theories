module

public import SigmaModel.Proofs.Loc.Score.Action
public import SigmaModel.Proofs.Loc.Score.Assembly
public import SigmaModel.Proofs.Loc.Score.Budget
public import SigmaModel.Proofs.Loc.Score.Transition

/-! The pointwise derivative error at one site in `LocChordScore`, L3050–L3070. -/

public section

namespace SigmaModel.LocScore

open Bg

theorem scoreAtSite_bound {n L : ℕ} [NeZero L] (hn : 2 ≤ n)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {K : StepRules} {C_L : ℝ} {σ : ℕ → ℕ → ℝ}
    (hK : LocRegularRules K φ L A C_L σ) (hC_L : 0 ≤ C_L) (hUpper : 0 ≤ F.upper)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (hκ : ∀ i, IsForm F (κ i))
    (hκ₀ : κ 0 = laplaceForm) (hTower : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)] (i : ℕ) (ht : 3 ≤ t i) :
    let X := rectChain t w
    let T := X.per i
    let T' := X.per (i + 1)
    let g := ordinaryGrid φ L
    ∀ (b : ℕ → ℝ) (β s M N Δ u δ ρ : ℝ) (m : ℕ),
    ∀ (q₀ : Config (X.Grp i) n) (q₁ : Config (X.Grp (i + 1)) n) (e : Sph n)
      (x j : X.Grp i) (d : Amb n) (f : TermFamily ℝ n (X.Grp i)),
    let B := M * s ^ 30
    let ε := 2 * B / Real.sqrt (b i)
    let U := 6 * N
    let expo := if i = 0 then fun q' => -periodEnergy T.proj β q'
      else locExponent T K i (b i) u f true (s ^ 14) q₀
    T.IsCoarse g T' → (i = 0 → b i = β) →
    1 ≤ b i → 0 ≤ b (i + 1) → |b (i + 1) - b i| ≤ Δ → 0 ≤ Δ →
    1 ≤ s → 4 * L + 4 ≤ s → 2 * s ^ 14 ≤ s ^ 20 →
    1 ≤ M → 0 ≤ N → ‖d‖ ≤ N → inner ℝ (e : Amb n) d = 0 →
    0 < u → U / Real.sqrt (b i) ≤ u → U ^ 2 ≤ b i →
    0 ≤ δ → ε ≤ 1 / 4 → (T.graphDist x j : ℝ) ≤ s ^ 14 →
    Real.exp (-(F.rate / 2) * s ^ 14) ≤ (b i)⁻¹ →
    ρ ≤ (b i)⁻¹ → (2 * s ^ 14 + 1) ^ 2 * δ ≤ (b i)⁻¹ →
    ‖(q₁ (T.blockOf g T' j) : Amb n) - e‖ ≤ 2 * ε →
    (0 < i → f.IsRegular T 8 m u 64 δ) →
    (∀ k, (T.graphDist x k : ℝ) ≤ s ^ 20 →
      1 / 2 ≤ inner ℝ (e : Amb n) (q₀ k : Amb n) ∧ ‖chartCoord (b i) e (q₀ k)‖ ≤ B) →
    (∀ R : Amb n →L[ℝ] Amb n, SpinSkew R → ‖R‖ ≤ 1 →
      DifferentiableAt ℝ (fun a : Fin 1 → ℝ =>
        X.locAction K.grid b β i (locSpinFlow [(j, R)] a q₀)) 0) →
    (∀ R : Amb n →L[ℝ] Amb n, SpinSkew R → ‖R‖ ≤ 1 →
      |locWordDeriv [(j, R)] (fun q' => X.locAction K.grid b β i q' + expo q') q₀| ≤ M * ρ) →
    let Kt := foldKernel T.lift T.proj (convKer (κ i))
    let Qt := foldKernel T'.lift T.proj g.avg
    let z k := chartCoord (b i) e (q₀ k)
    let V Y := chartCoord (b (i + 1)) e (q₁ Y)
    let force := (∑ k, Kt j k • z k) + ∑ Y, Qt Y j • ((∑ k, Qt Y k • z k) - V Y)
    let Kloc := 2 * M * (M ^ 2 + 2) * F.upper * N + 120 * 9 * C_L * (4 * M) ^ 5 * U +
      (300 * (2 * M) ^ 3 + 4 * Δ * M) * N + 4 * M * N + M + 1
    |locWordDeriv [(j, chartGenerator (b i) e (q₀ j) d)] (fun q' =>
        X.locAction K.grid b β i q' - Real.log (X.locTransition K.grid b i q' q₁)) q₀ -
      inner ℝ (chartCoord (b i) e (q₀ j)) d / (b i * inner ℝ (e : Amb n) (q₀ j : Amb n) ^ 2) -
      inner ℝ d force| ≤ Kloc * (b i)⁻¹ * s ^ 178 := by
  intro X T T' g b β s M N Δ u δ ρ m q₀ q₁ e x j d f B ε U expo hTU hbase
    hb hb' hdb hΔ hs1 hsL hsN hM hN hd hTan hu hCap hUnit hδ hε' hj hTail hExp hBudget
    hV hf hChart hAction hNear Kt Qt z V force Kloc
  have hs0 := zero_le_one.trans hs1
  have hb0 := zero_lt_one.trans_le hb
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hj20 := hj.trans ((le_mul_of_one_le_left (pow_nonneg hs0 14)
    (by norm_num : (1 : ℝ) ≤ 2)).trans hsN)
  have hξ := (hChart j hj20).1
  have hz := (hChart j hj20).2
  let R := chartGenerator (b i) e (q₀ j) d
  have hRnorm : ‖R‖ ≤ U / Real.sqrt (b i) := by
    have he := chartGenerator_norm hb0 d hξ
    rw [div_eq_mul_inv]
    exact he.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq
      (by dsimp [U]; ring))
  have hU' : U ≤ Real.sqrt (b i) :=
    (sq_le_sq₀ hU (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hb0.le])
  have hRunit := hRnorm.trans ((div_le_one (Real.sqrt_pos.2 hb0)).mpr hU')
  have hRskew : SpinSkew R := chartGenerator_skew _ _ _ _
  have hDist (k : X.Grp i) (hk : (T.graphDist x k : ℝ) ≤ s ^ 20) :
      ‖(q₀ k : Amb n) - e‖ ≤ ε ∧ 1 - inner ℝ (e : Amb n) (q₀ k : Amb n) ≤ B ^ 2 / b i :=
    chartDistance_of_bound hb0 hB e (q₀ k)
      (le_trans (by norm_num) (hChart k hk).1) (hChart k hk).2
  have hLocal k (hk : (T.graphDist j k : ℝ) ≤ s ^ 14) :
      (T.graphDist x k : ℝ) ≤ s ^ 20 := by
    have hh : (T.graphDist x k : ℝ) ≤ T.graphDist x j + T.graphDist j k := by
      exact_mod_cast ObsLoads.graphDist_triangle T x j k
    linarith only [hh, hj, hk, hsN]
  have hChord (k l : X.Grp i) (hk : (T.graphDist j k : ℝ) ≤ s ^ 14)
      (hl : (T.graphDist j l : ℝ) ≤ s ^ 14) :
      ‖(q₀ k : Amb n) - q₀ l‖ ≤ 4 * B / Real.sqrt (b i) := by
    rw [show (q₀ k : Amb n) - q₀ l = ((q₀ k : Amb n) - e) - ((q₀ l : Amb n) - e) by abel]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hDist k (hLocal k hk)).1 (hDist l (hLocal l hl)).1).trans_eq
        (by dsimp [ε]; ring))
  have hD : 1 ≤ 4 * B := by
    have h : 1 ≤ B := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hs1)
    linarith only [h]
  obtain ⟨vA, hvA', hAb⟩ := exponentChart_bound φ K hK.2.2.2.1 hK.2.2.2.2.1
    hK.2.2.1 hK.1 κ C hκ hκ₀ hTower i (t i) (w i) ht
    (hK.2.2.2.2.2 i) hbase hb hu (pow_nonneg hs0 14) hB hD hU hC_L hδ f hf q₀ e j d hTan hξ hz
    (fun k hk => ⟨(by linarith only [(hChart k (hLocal k hk)).1]), (hChart k (hLocal k hk)).2⟩)
    hChord hRnorm (hRnorm.trans hCap) hTail

  have hDist' k (hk : (T.graphDist x k : ℝ) ≤ s ^ 20) :
      ‖(q₀ k : Amb n) - e‖ ≤ 2 * ε ∧ 1 - inner ℝ (e : Amb n) (q₀ k : Amb n) ≤ ε ^ 2 := by
    refine ⟨(hDist k hk).1.trans (by linarith only [hε0]), (hDist k hk).2.trans ?_⟩
    dsimp [ε]
    rw [div_pow, Real.sq_sqrt hb0.le]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg B]) hb0.le
  have hBlock (k : Lattice) (hk : k ∈ g.block) :
      let q' := q₀ (T.siteOf g T' (T.blockOf g T' j) k)
      ‖(q' : Amb n) - e‖ ≤ 2 * ε ∧ 1 - inner ℝ (e : Amb n) (q' : Amb n) ≤ ε ^ 2 := by
    have hdist := blockSite_near T T' φ hK.1 hTU j hk
    have hk' : (T.graphDist j (T.siteOf g T' (T.blockOf g T' j) k) : ℝ) ≤ 2 * L := by
      exact_mod_cast hdist
    have hx' : (T.graphDist x (T.siteOf g T' (T.blockOf g T' j) k) : ℝ) ≤
        T.graphDist x j + T.graphDist j (T.siteOf g T' (T.blockOf g T' j) k) := by
      exact_mod_cast ObsLoads.graphDist_triangle T x j _
    have hp := pow_le_pow_right₀ hs1 (by norm_num : 1 ≤ (14 : ℕ))
    rw [pow_one] at hp
    exact hDist' _ (by linarith only [hx', hj, hk', hsL, hp, hsN])
  obtain ⟨vT, hvT, hTb⟩ := transitionChart_bound (X := X) hn (fun _ => g) b i
    hK.1 hTU hb hb' hdb hε0 hε' j q₀ q₁ e d hTan hξ (hDist' j hj20).1 hV hBlock
  have hvT' : HasDerivAt
      (fun a => -Real.log (X.locTransition K.grid b i (siteCurve j R q₀ a) q₁)) vT 0 :=
    hK.2.1.symm ▸ hvT
  have hDeriv := (siteCurve_differentiable j R q₀ (X.locAction K.grid b β i)
    (hAction R hRskew hRunit)).hasDerivAt
  let vv := deriv (fun a => X.locAction K.grid b β i (siteCurve j R q₀ a)) 0 - vA
  have hvv : HasDerivAt (fun a => X.locAction K.grid b β i (siteCurve j R q₀ a) +
      expo (siteCurve j R q₀ a)) vv 0 := by
    have hvA'' : HasDerivAt (fun a => -expo (siteCurve j R q₀ a)) vA 0 := hvA'
    have he : (fun a => X.locAction K.grid b β i (siteCurve j R q₀ a) + expo (siteCurve j R q₀ a)) =
        (fun a => X.locAction K.grid b β i (siteCurve j R q₀ a)) -
          (fun a => -expo (siteCurve j R q₀ a)) := by
      funext a
      simp only [Pi.sub_apply, sub_neg_eq_add]
    rw [he]
    exact hDeriv.sub hvA''
  have hvvB : |vv| ≤ M * ρ := by
    rw [← wordDeriv_singleton j R q₀ (fun q' => X.locAction K.grid b β i q' + expo q') hvv]
    exact hNear R hRskew hRunit
  have hJac := chartJacobian_bound hb0 hB e (q₀ j) d hξ hz
  have hSum := siteScore_combine K.grid b β i e q₀ q₁ j d expo hvv hvA' hvT' hvvB hAb hTb hJac
  simp only [force, inner_add_right]
  exact hSum.trans (siteError_budget hs1 hb0 (zero_le_one.trans hM) hN hU hC_L hΔ
    hUpper (norm_nonneg d) hd hExp hBudget)

end SigmaModel.LocScore
