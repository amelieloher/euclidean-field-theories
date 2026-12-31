module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Exp.Energy.ResidualBound
public import SigmaModel.Proofs.Exp.Energy.AbsorbScales

/-!
# EnergyLowerAt

The regional energy lower bound, with the cut measured from midpoints and centres
(L1253–L1297, L6861–L6870). The mark gains absorb the disabled-square and mean losses
after increasing the block side, and the remaining exponential and cubic errors
after increasing the strength.
-/

public section

namespace SigmaModel.EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (s : StepState n G G') (A : G' → Option Lattice)

open Classical in
private theorem local_energy_bound {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hc : X.T.IsCoarse X.g X.T') (hP : X.IsPlaced s) (hm : X.IsMarked s A)
    {c B D τ C R Cmask Ccount t : ℝ} (hb : StepBounds X c B D τ)
    (hc' : 0 ≤ c) (hB : 1 ≤ B) (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hR : 0 < R) (hrate : 2 / R ≤ c) (hR' : X.S.rStar = R)
    (hc₀ : 0 ≤ X.S.c₀) (hc₀' : X.S.c₀ ≤ 1) (hd : 0 ≤ X.S.dStar)
    (hu : 0 < X.u) (hu₀ : X.u ≤ X.u') (hu' : X.u' ≤ 2 * X.u)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hCount : 0 ≤ Ccount)
    (hcard : ((coarseAssigned X s).card : ℝ) ≤ Ccount * (X.M : ℝ) ^ 2 * s.m.card)
    (hradius : R * Real.log (2 / X.u) ≤ X.M)
    (hcount : ∀ f : X.edges s.B, ∑ e ∈ fineAssigned X s,
      Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / R) ≤ Cmask)
    (hmean : ∀ Y ∈ meanBlocks X s,
      ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
        256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y)
    (ht₀ : 0 ≤ t) (ht : t ≤ min (X.S.c₀ / 128) (X.S.dStar / 4))
    (ht' : t ≤ 1 / 2) (ht'' : t ≤ X.S.c₀ / 2 - X.S.dStar)
    (ha : 8 * B ^ 2 / X.g.side ≤ √X.S.c₀ / 8)
    (had : (8 * B ^ 2 / X.g.side) * √X.S.c₀ ≤ X.S.dStar / 4)
    (hW : 8 * B ^ 2 + 1 ≤ X.W)
    (hloss : (8 * B ^ 2 / X.g.side) * (B * Cmask + B) +
      8 * B ^ 2 * C / X.g.side ≤ X.S.dStar / 2)
    (herr : (16 * B * Ccount * ((8 + 4 * B) * D ^ 2 + 256 * B * (X.g.side : ℝ) ^ 2)) *
      (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3) ≤ t / 2 * X.u ^ 2) :
    t / 2 * X.u ^ 2 * s.m.card ≤ X.unselected s A := by
  let a := 8 * B ^ 2 / (X.g.side : ℝ)
  let b := a * (B * Cmask + B)
  let cLoss := 8 * B ^ 2 * C / (X.g.side : ℝ)
  let w := 8 * B ^ 2
  have hshift (i : Fin 2) (e : X.edges s.B) (he : e ∈ fineAssigned X s) :
      ‖(data X s A).zw (Sum.inl (i, e))‖ ≤ a * X.u := by
    have h := local_shift_fine X s A hg.lawful hc hm hc' hR hrate (hu.le.trans hu₀) hR' hc₀' hB
      hb.root' hb.M₁ e i he
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ B / (X.g.side : ℝ) * (4 * B) by positivity)
    convert hh using 1 <;> (try dsimp [a]) <;> ring
  have hshift' (Y : s.B) (hY : Y ∈ blockAssigned X s) :
      ‖(data X s A).zw (Sum.inr Y)‖ ≤ w * X.u := by
    have h := local_shift_block X s A hg.lawful hc hm hc' hR hrate (hu.le.trans hu₀) hR' hc₀' hB
      hb.root' hb.M₂ Y hY
    dsimp [w]
    nlinarith only [h, mul_le_mul_of_nonneg_left hu' (show 0 ≤ 4 * B ^ 2 by positivity)]
  have hmask := regional_fine_loss X s A hg.lawful hc hP hm hM hc' hR
    (show 0 ≤ a by dsimp [a]; positivity) (by linarith : 0 ≤ B) hu hR' hradius
    hb.root (hshift 1) hcount
  have hmask' : ∑ e ∈ fineAssigned X s, (if (data X s A).mask e = 0 then
        ‖(data X s A).zw (Sum.inl (1, e))‖ * ‖(data X s A).X (1, e)‖ else 0) ≤
      b * X.u * ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖ := by
    convert hmask using 1
    dsimp [b]
    ring
  have hres := residual_loss X s A hg hc hP hm hb hc' hB hD hτ hC hR hrate hR' hc₀' hu.le hu₀ hu'
    hM hCount hcard hmean
  have hres' : -(cLoss * X.u * ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖) -
      (t / 2) * X.u ^ 2 * s.m.card ≤ assignedResidual X s A := by
    have hh := mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg (α := ℝ) s.m.card)
    dsimp [cLoss]
    nlinarith only [hres, hh]
  exact absorb_mark_gains X s A hg.lawful hc hP hm hM hc₀ hd hu.le hu₀ ht₀ ht ht' ht'' ha had
    hW (hshift 0) hshift' hmask' hres' hloss

private theorem large_side_constants {B C Cmask c₀ d : ℝ}
    (hc₀ : 0 < c₀) (hd : 0 < d) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ ℓ : ℕ, L₀ ≤ ℓ →
      8 * B ^ 2 / ℓ ≤ √c₀ / 8 ∧
      (8 * B ^ 2 / ℓ) * √c₀ ≤ d / 4 ∧
      (8 * B ^ 2 / ℓ) * (B * Cmask + B) + 8 * B ^ 2 * C / ℓ ≤ d / 2 := by
  let R := max 2 (max (64 * B ^ 2 / √c₀)
    (max (32 * B ^ 2 * √c₀ / d) (16 * B ^ 2 * (B * Cmask + B + C) / d)))
  obtain ⟨L, hL⟩ := exists_nat_ge R
  have hL₂ : 2 ≤ L := by
    have h := (le_max_left _ _).trans hL
    exact_mod_cast h
  refine ⟨L, hL₂, fun ℓ hℓ => ?_⟩
  have hL' : R ≤ (ℓ : ℝ) := hL.trans (by exact_mod_cast hℓ)
  have hℓ₀ : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have h₁ : 64 * B ^ 2 / √c₀ ≤ (ℓ : ℝ) :=
    (le_max_left _ _).trans ((le_max_right 2 _).trans hL')
  have h₂ : 32 * B ^ 2 * √c₀ / d ≤ (ℓ : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hL'))
  have h₃ : 16 * B ^ 2 * (B * Cmask + B + C) / d ≤ (ℓ : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hL'))
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hℓ₀ (by norm_num)]
    linarith [(div_le_iff₀ hs).mp h₁]
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hℓ₀ (by norm_num)]
    linarith [(div_le_iff₀ hd).mp h₂]
  · rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ hℓ₀ (by norm_num)]
    nlinarith only [(div_le_iff₀ hd).mp h₃]

private theorem geometry_constants {Cl : StepClass} (h : Cl.IsValid) :
    0 < Cl.c₀ ∧ 0 < Cl.R ∧ 2 / Cl.R ≤ Cl.c := by
  have hc₀ : 0 < Cl.c₀ := by linarith [h.d_pos, h.d_lt]
  have hs : (1 : ℝ) ≤ √2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  have hR : 0 < Cl.R := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos h.c_pos.le hn
    linarith [h.radius]
  exact ⟨hc₀, hR, (div_le_iff₀ hR).mpr (by linarith [h.radius, hs])⟩

private theorem regular_energy {Cl : StepClass} (hv : Cl.IsValid)
    {L k : ℕ} {σ : ℕ → ℕ → ℝ} {a W Kc P H Kscale : ℝ}
    (hreg : X.toStepData.IsRegular Cl n L σ a W Kc P H k)
    (hlarge : X.toStepData.IsLarge 3 Kscale) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hm : X.IsMarked s A)
    {B D C Cmask Ccount t E : ℝ}
    (hB : 1 ≤ B) (hB' : Real.exp (2 * Cl.c) * Cl.B ≤ B)
    (hD : 4 * B * ((5 * L : ℕ) + 1 : ℝ) ≤ D)
    (hC : 0 ≤ C) (hCount : 0 ≤ Ccount) (ht : 0 < t)
    (ht₁ : t ≤ min (Cl.c₀ / 128) (Cl.d / 4))
    (ht₂ : t ≤ 1 / 2) (ht₃ : t ≤ Cl.c₀ / 2 - Cl.d)
    (hW : 8 * B ^ 2 + 1 ≤ W)
    (hSide : ∀ ℓ : ℕ, L ≤ ℓ →
      8 * B ^ 2 / ℓ ≤ √Cl.c₀ / 8 ∧
      (8 * B ^ 2 / ℓ) * √Cl.c₀ ≤ Cl.d / 4 ∧
      (8 * B ^ 2 / ℓ) * (B * Cmask + B) + 8 * B ^ 2 * C / ℓ ≤ Cl.d / 2)
    (hE : 16 * B * Ccount * ((8 + 4 * B) * D ^ 2 + 256 * B * (5 * (L : ℝ)) ^ 2) ≤ E)
    (hK : 1 ≤ Kscale) (hK₁ : 2000000 ≤ Kscale)
    (hK₂ : 5 * (L : ℝ) + 1 ≤ Kscale)
    (hK₃ : 2000000 * (5 * (L : ℝ)) / Cl.c ≤ Kscale)
    (hK₄ : Cl.R ≤ Kscale) (hK₅ : 8 * E / t ≤ Kscale)
    (hcard : ((coarseAssigned X s).card : ℝ) ≤ Ccount * (X.M : ℝ) ^ 2 * s.m.card)
    (hcount : ∀ f : X.edges s.B, ∑ e ∈ fineAssigned X s,
      Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / Cl.R) ≤ Cmask)
    (hmean : ∀ Y ∈ meanBlocks X s,
      ‖blockMean X.T X.T' X.g s.q Y - X.chosen A s.q Y‖ ≤
        256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 + C / X.g.side * meanLong X s Y) :
    t / 2 * X.u ^ 2 * s.m.card ≤ X.unselected s A := by
  obtain ⟨ε, κ, C₁, hS, hO, -⟩ := hreg.kernels
  have hS₀ : X.S.c₀ = Cl.c₀ := congrArg StepGeometry.c₀ hS
  have hS₁ : X.S.dStar = Cl.d := congrArg StepGeometry.dStar hS
  have hS₂ : X.S.rStar = Cl.R := congrArg StepGeometry.rStar hS
  have hside : L ≤ X.g.side ∧ X.g.side ≤ 5 * L := by
    rcases hreg.side with h | h <;> omega
  have hsideR : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast hside.2
  have hside_pos : (0 : ℝ) < X.g.side := by exact_mod_cast hO.grid.lawful.side_pos
  have hM : (X.g.side : ℝ) + 1 ≤ X.M := by linarith [hlarge.range.1]
  have hD' : 4 * B * ((X.g.side : ℝ) + 1) ≤ D := by
    refine le_trans ?_ hD
    push_cast
    gcongr
  have hD₁ : 1 ≤ D := by
    nlinarith [mul_nonneg (show 0 ≤ B - 1 by linarith) hside_pos.le]
  rw [← hS₀] at hO
  let τ := Real.exp (-(Cl.c / (X.g.side : ℝ)) * cutRange X.M)
  have hb := step_bounds X hO hc hv.c_pos hv.B_pos hB hB' hD'
  have htau : τ ≤ Real.exp (-(X.M : ℝ) / Kscale) := cutoff_tail X.toStepData hv.c_pos
    hside_pos hK ((div_le_div_of_nonneg_right (by gcongr) hv.c_pos.le).trans hK₃)
    (hK₁.trans hlarge.range.1)
  have hE' : 16 * B * Ccount * ((8 + 4 * B) * D ^ 2 +
      256 * B * (X.g.side : ℝ) ^ 2) ≤ E := by
    refine le_trans ?_ hE
    gcongr
  have hE₀ : 0 ≤ E := le_trans (by positivity) hE'
  have herr := error_absorb X.toStepData hK hE₀ ht hK₅ hlarge htau
  have herr' : 16 * B * Ccount * ((8 + 4 * B) * D ^ 2 + 256 * B * (X.g.side : ℝ) ^ 2) *
      (X.M : ℝ) ^ 2 * (X.u * τ + X.u ^ 3) ≤ t / 2 * X.u ^ 2 := by
    refine le_trans ?_ herr
    have hu := hlarge.ratioU.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE' (sq_nonneg _))
      (by positivity)
  have hradius : Cl.R * Real.log (2 / X.u) ≤ X.M := by
    by_cases hlog : 0 ≤ Real.log (2 / X.u)
    · exact (mul_le_mul_of_nonneg_right hK₄ hlog).trans hlarge.mask
    · exact (mul_nonpos_of_nonneg_of_nonpos (geometry_constants hv).2.1.le
        (le_of_not_ge hlog)).trans (Nat.cast_nonneg _)
  obtain ⟨ha, had, hloss⟩ := hSide X.g.side hside.1
  obtain ⟨hc₀, hR, hrate⟩ := geometry_constants hv
  have hu := hlarge.ratioU.1
  refine local_energy_bound X s A hO.grid hc hP hm hb hv.c_pos.le hB hD₁ (by positivity)
    hC hR hrate hS₂ (by rw [hS₀]; exact hc₀.le) (by rw [hS₀]; exact hv.c₀_lt.le)
    (by rw [hS₁]; exact hv.d_pos.le) hu hlarge.ratioU.2.1 hlarge.ratioU.2.2 hM hCount
    hcard hradius hcount hmean ht.le (by rwa [hS₀, hS₁]) ht₂ (by rwa [hS₀, hS₁])
    (by rwa [hS₀]) (by rwa [hS₀, hS₁]) (by rwa [hreg.scaleW])
    (by rwa [hS₁]) herr'

end SigmaModel.EnergyLowerAt

namespace SigmaModel

open EnergyLowerAt in
/-- The regional energy lower bound (L1253–L1297 and L6861–L6870). -/
theorem EnergyLowerAt.proof_of (hS : LargeStep.Stmt) : EnergyLowerAt.Stmt := by
  intro n Cl hn hv
  obtain ⟨hc₀, hR, hrate⟩ := geometry_constants hv
  let B := max 1 (Real.exp (2 * Cl.c) * Cl.B)
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : Real.exp (2 * Cl.c) * Cl.B ≤ B := le_max_right _ _
  obtain ⟨C, hC, hmean⟩ := sampled_mean_bound Cl.A
  obtain ⟨Cmask, hCmask, hmask⟩ := edge_exp_budget (1 / Cl.R) (by positivity)
  obtain ⟨Ccount, hCount, hcard⟩ := assigned_count
  let t := min (Cl.c₀ / 128) (Cl.d / 4)
  have ht : 0 < t := lt_min (by positivity) (by linarith [hv.d_pos])
  have ht₁ : t ≤ min (Cl.c₀ / 128) (Cl.d / 4) := le_rfl
  have ht₂ : t ≤ 1 / 2 := by
    have h := min_le_left (Cl.c₀ / 128) (Cl.d / 4)
    dsimp [t]
    linarith [hv.c₀_lt]
  have ht₃ : t ≤ Cl.c₀ / 2 - Cl.d := by
    have h := min_le_left (Cl.c₀ / 128) (Cl.d / 4)
    dsimp [t]
    linarith [hv.d_lt]
  obtain ⟨L₀, hL₀, hSide⟩ := large_side_constants (B := B) (C := C) (Cmask := Cmask)
    hc₀ hv.d_pos
  obtain ⟨P₀, hS⟩ := hS n 3 Cl hn
  unfold ForDiskSteps Uniformly
  refine ⟨0, L₀, P₀, ?_⟩
  intro L hL σ a
  let D := 4 * B * (5 * (L : ℝ) + 1)
  let E := 16 * B * Ccount * ((8 + 4 * B) * D ^ 2 + 256 * B * (5 * (L : ℝ)) ^ 2)
  let Kscale := 1 + 2000000 + (5 * (L : ℝ) + 1) + 2000000 * (5 * (L : ℝ)) / Cl.c +
    Cl.R + 8 * E / t
  have hE : 0 ≤ E := by dsimp [E, D]; positivity
  have hLreal : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hKnon : 0 ≤ 2000000 * (5 * (L : ℝ)) / Cl.c := by
    exact div_nonneg (by positivity) hv.c_pos.le
  have hKerror : 0 ≤ 8 * E / t := by positivity
  have hK : 1 ≤ Kscale := by dsimp [Kscale]; linarith
  have hK₁ : 2000000 ≤ Kscale := by dsimp [Kscale]; linarith
  have hK₂ : 5 * (L : ℝ) + 1 ≤ Kscale := by dsimp [Kscale]; linarith
  have hK₃ : 2000000 * (5 * (L : ℝ)) / Cl.c ≤ Kscale := by dsimp [Kscale]; linarith
  have hK₄ : Cl.R ≤ Kscale := by dsimp [Kscale]; linarith
  have hK₅ : 8 * E / t ≤ Kscale := by dsimp [Kscale]; linarith
  let K := max 1 (2 / t)
  have hK' : 1 ≤ K := le_max_left _ _
  have hKinv : K⁻¹ ≤ t / 2 := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < K)).2
    have h := (div_le_iff₀ ht).mp (le_max_right 1 (2 / t))
    linarith
  refine ⟨8 * B ^ 2 + 1, by nlinarith [sq_nonneg B], fun W hW => ⟨1, le_rfl, fun Kc _ => ?_⟩⟩
  refine ⟨K, hK', fun P hP => ?_⟩
  obtain ⟨H₀, hH⟩ := hS P hP L (hL₀.trans hL) Kscale hK
  refine ⟨H₀, fun H hH' k hk X₀ hreg => ?_⟩
  have hlarge := hH H hH' σ a W Kc k hk X₀ hreg
  intro 𝕜 _ G G' _ _ X r δ κ hX hregular s A hplaced hmarked
  subst X₀
  have hgr := (hreg.kernels).choose_spec.choose_spec.choose_spec.2.1.grid
  have hside : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by
    rcases hreg.side with he | he
    · rw [he]; linarith
    · rw [he]; push_cast; rfl
  have hM : (X.g.side : ℝ) ≤ X.M := by linarith [hlarge.range.1]
  have hcard' := hcard G G' 𝕜 n X s hgr.lawful hregular.coarse hM
  have hmean' (Y : s.B) (hY : Y ∈ meanBlocks X s) :=
    local_mean_error X s A hgr hmarked hlarge.ratioU.1.le hmean Y hY
  have hmask' := assigned_exp_budget X s hmask
  have hD : 4 * B * ((5 * L : ℕ) + 1 : ℝ) ≤ D := by dsimp [D]; push_cast; rfl
  have h := regular_energy X s A hv hreg hlarge hregular.coarse hplaced hmarked
    hB hB' hD hC.le hCount.le ht ht₁ ht₂ ht₃ hW (fun ℓ hℓ => hSide ℓ (hL.trans hℓ))
    (le_refl E) hK hK₁ hK₂ hK₃ hK₄ hK₅ hcard' hmask' hmean'
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKinv (sq_nonneg X.u))
    (Nat.cast_nonneg _)).trans h

end SigmaModel
