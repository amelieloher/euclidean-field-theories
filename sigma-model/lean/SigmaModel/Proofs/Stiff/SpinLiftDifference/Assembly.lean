module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.FarCase
public import SigmaModel.Proofs.Compact.Force.Geometry

/-!
# SpinLiftDifference from its two sources

P2:L2684–2691. If the changed set is near, or the labels spread over a quarter of the distance to
it, the size bound of `SpinLiftJets` at both fields gives the estimate. Otherwise the two composed
jets are compared through the state which has the second spins near the label
(`Pair.far_case`), with the predictions and frames of `FrameFieldDifference`.
-/

public section

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor

/-- The change of the spins at a site away from the changed set. -/
private theorem spin_difference {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V₀ V₁ : Config g.Y (d+1)} {E₀ E₁ : Stiff.Frame d g.X} {C ρ : ℝ} (hC : 0 ≤ C)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (h : FrameConclusion D V₀ V₁ E₀ E₁ C ρ)
    (z : EuclidCoords g.X d) (x : g.X) (hx : 0 < changedDist V₀ V₁ (g.index x)) :
    ‖D.q V₁ E₁ z x - D.q V₀ E₀ z x‖ ≤
      2 * C * D.tests.τ * Real.exp (-ρ * changedDist V₀ V₁ (g.index x)) := by
  set u : Amb d := cutCoord D.trunc D.tests.τ (euclidSite z x) with hu
  have hun : ‖u‖ ≤ 1 := (norm_cutCoord_le D.trunc hτ _).trans (by linarith)
  have hsq : Real.sqrt (1 - ‖u‖^2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg ‖u‖]
  set B : ℝ := C * D.tests.τ * Real.exp (-ρ * changedDist V₀ V₁ (g.index x)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hC hτ.le) (Real.exp_nonneg _)
  have h1 : ‖D.pred V₁ x - D.pred V₀ x‖ ≤ B := ((h x).1 hx).1
  have h2 : ‖E₁ x u - E₀ x u‖ ≤ B :=
    (((h x).1 hx).2 u).trans (mul_le_of_le_one_right hB0 hun)
  have he : D.q V₁ E₁ z x - D.q V₀ E₀ z x =
      Real.sqrt (1 - ‖u‖^2) • (D.pred V₁ x - D.pred V₀ x) + (E₁ x u - E₀ x u) := by
    change (Real.sqrt (1 - ‖u‖^2) • D.pred V₁ x + E₁ x u) -
      (Real.sqrt (1 - ‖u‖^2) • D.pred V₀ x + E₀ x u) = _
    rw [smul_sub]
    abel
  have h3 : ‖Real.sqrt (1 - ‖u‖^2) • (D.pred V₁ x - D.pred V₀ x)‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hsq).trans h1
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h3 h2).trans_eq ?_)
  rw [hB]
  ring

/-- The last step where the size bound suffices. -/
private theorem near_case {a b CJ X Y L rate ρJ R diam r C : ℝ}
    (ha : |a| ≤ CJ * X * L * Real.exp (-ρJ * diam))
    (hb : |b| ≤ CJ * X * L * Real.exp (-ρJ * diam)) (hCJ : 0 ≤ CJ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hL : 0 ≤ L) (hrate : 0 ≤ rate) (hρ : 8 * rate ≤ ρJ) (hdiam : 0 ≤ diam)
    (h : r ≤ R ∨ r / 4 ≤ diam) (hR : 0 ≤ R) (hC : 2 * CJ * Real.exp (rate * R) ≤ C) :
    |a - b| ≤ C * (X + Y) * L * Real.exp (-rate * (diam + r)) := by
  have h8 := mul_le_mul_of_nonneg_right hρ hdiam
  have h0 : 0 ≤ rate * diam := mul_nonneg hrate hdiam
  have hexp : Real.exp (-ρJ * diam) ≤
      Real.exp (rate * R) * Real.exp (-rate * (diam + r)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    rcases h with h | h
    · have := mul_le_mul_of_nonneg_left h hrate
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (show r ≤ 4 * diam by linarith) hrate
      have h2 : 0 ≤ rate * R := mul_nonneg hrate hR
      linarith
  refine (abs_sub a b).trans ((add_le_add ha hb).trans ?_)
  have hP : 0 ≤ CJ * X * L := mul_nonneg (mul_nonneg hCJ hX) hL
  have h1 := mul_le_mul_of_nonneg_left hexp hP
  have hE := Real.exp_nonneg (-rate * (diam + r))
  have h2 : 2 * CJ * Real.exp (rate * R) * X ≤ C * (X + Y) :=
    mul_le_mul hC (le_add_of_nonneg_right hY) hX
      ((mul_nonneg (mul_nonneg zero_le_two hCJ) (Real.exp_nonneg _)).trans hC)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hL) hE
  linarith

/-- P2:L2684–2691, from the size bound of the composed jets and the change of the predictions and
frames. -/
theorem of_inputs (hJets : SpinLiftJets.Stmt) (hFrames : FrameFieldDifference.Stmt) :
    SpinLiftDifference.Stmt := by
  intro d hd c B a hc hB ha trunc rate₁ hrate₁
  obtain ⟨ρJ, hρJ, LJ, _, hJ⟩ := hJets d hd c B a hc hB ha trunc rate₁ hrate₁
  obtain ⟨ρ, hρ, LF, _, hF'⟩ := hFrames d hd c B a hc hB ha
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  obtain ⟨Sw, _, hSw⟩ := CompactForce.radial_moment (ρ / 4) (by positivity) 0
  obtain ⟨Sr, _, hSr⟩ := CompactForce.radial_moment rate₁ hrate₁ 0
  obtain ⟨K, hK1, hfine⟩ := fineFun_jets d trunc
  let Cn : Consts :=
    { B := B
      a := a
      S := max 1 S
      r := 0
      χ := trunc
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := le_rfl
      r_le := by positivity
      r_le' := by norm_num
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  set κ : ℝ := min (ρ / 16) (rate₁ / 4) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  set rate : ℝ := min (ρJ / 8) (κ / 4) with hrate
  have hrate0 : 0 < rate := lt_min (by positivity) (by positivity)
  refine ⟨rate, hrate0, max (max LJ LF) (max 10 ⌈48 * B * max 1 S⌉₊),
    le_trans (le_max_left _ _) (le_max_right _ _), fun L hL => ?_⟩
  have hLJ : LJ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLF : LF ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  obtain ⟨CJ, τJ, hCJ, hτJ, _, hJ'⟩ := hJ L hLJ
  obtain ⟨CF, τF, hCF, hτF, _, hF''⟩ := hF' L hLF
  set BS : ℝ := B * max 1 S with hBS
  have hBS0 : 0 ≤ BS := mul_nonneg hB.le (zero_le_one.trans (le_max_left _ _))
  set Z : ℝ := 16 + 128 * BS + 128 * BS ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  have hZ16 : 16 ≤ Z := by
    have := sq_nonneg BS
    linarith
  set R₀ : ℝ := 2 / ρ * Real.log (16 * CF + 1) with hR₀
  have hR0 : 0 ≤ R₀ := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  set Cfar : ℝ := Pair.farConstant L d rate₁ CF (2 * CF + 2) K Sw Sr with hCfar
  set C : ℝ := max (2 * CJ * Real.exp (rate * R₀)) Cfar with hC
  have hC0 : 0 < C := lt_of_lt_of_le
    (mul_pos (mul_pos two_pos hCJ) (Real.exp_pos _)) (le_max_left _ _)
  refine ⟨C, min τJ (min τF Z⁻¹), hC0, lt_min hτJ (lt_min hτF (inv_pos.mpr hZ0)),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (inv_lt_one_of_one_lt₀ (by linarith)), ?_⟩
  intro g hgL hg D hbump htr hτ hτ0 hprec F X Y hX hY hF V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hm z m
    hm1 hm7 I v hv i
  have hτJ' : D.tests.τ ≤ τJ := hτ0.trans (min_le_left _ _)
  have hτF' : D.tests.τ ≤ τF := hτ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτZ : D.tests.τ ≤ Z⁻¹ := hτ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ1 : D.tests.τ ≤ 1 :=
    hτZ.trans (inv_le_one_of_one_le₀ (by linarith))
  set r : ℝ := changedDist V₀ V₁ (blockLabel g (I i)) with hr
  have hr0 : 0 ≤ r := changedDist_nonneg _ _ _
  have hcut : 0 ≤ cutLoss D.tests.τ z I := cutLoss_nonneg hτ hτ1 z I
  have hdiam0 : (0 : ℝ) ≤ diameter (blockLabel g ∘ I) := Nat.cast_nonneg _
  by_cases hcase : r ≤ R₀ ∨ r / 4 ≤ diameter (blockLabel g ∘ I)
  · have hsize (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * D.tests.τ)) (E : Stiff.Frame d g.X)
        (hE : Stiff.IsFrame (D.pred V) E) :=
      hJ' g hgL hg D hbump htr hτ hτJ' hprec F X Y hX hF V hV E hE z m hm1 (by omega) I v hv
    exact near_case (hsize V₁ hV₁ E₁ hE₁) (hsize V₀ hV₀ E₀ hE₀) hCJ.le hX hY hcut hrate0.le
      (by have := min_le_left (ρJ / 8) (κ / 4); rw [← hrate] at this; linarith) hdiam0 hcase
      hR0 (le_max_left _ _)
  rw [not_or, not_le, not_le] at hcase
  obtain ⟨hrR, hdr⟩ := hcase
  have ⟨_, _, _, _, hsum, hpred⟩ := hprec
  have hL10 : 10 ≤ g.L := by
    rw [hgL]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hgrad : 48 * Cn.B * Cn.S ≤ g.L := by
    change 48 * B * max 1 S ≤ g.L
    rw [hgL]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hsmallτ : D.tests.τ * (16 + 128 * (Cn.B * Cn.S) + 128 * (Cn.B * Cn.S) ^ 2) ≤ 1 := by
    change D.tests.τ * Z ≤ 1
    have h := mul_le_mul_of_nonneg_right hτZ hZ0.le
    rwa [inv_mul_cancel₀ hZ0.ne'] at h
  have hgeo (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * D.tests.τ)) (E : Stiff.Frame d g.X)
      (hE : Stiff.IsFrame (D.pred V) E) : Base D V E ∧ (∀ x, ‖D.q V E z x‖ = 1) ∧
        ∀ (x : g.X) (μ : Fin 2),
          ‖D.q V E z x - D.q V E z (x + step g.fine g.fine μ)‖ < D.tests.τ / 2 := by
    let G : Geo Cn d :=
      { g := g
        D := D
        V := V
        E := E
        legal := hg
        L10 := hL10
        grad := hgrad
        bump := hbump
        trunc := htr
        τ_pos := hτ
        τ_small := hsmallτ
        sum_one := hsum
        pred := hpred
        chartV := hV
        frame := hE }
    exact ⟨⟨hE, G.PV0_ne⟩, G.norm_q z, G.q_chord z⟩
  obtain ⟨hb₀, hu₀, hc₀⟩ := hgeo V₀ hV₀ E₀ hE₀
  obtain ⟨hb₁, hu₁, hc₁⟩ := hgeo V₁ hV₁ E₁ hE₁
  have hcon : FrameConclusion D V₀ V₁ E₀ E₁ CF ρ :=
    hF'' g hgL hg D hbump hτ hτF' hprec V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hm
  have : NeZero g.coarse := g.coarse_pos
  let P : Pair g d :=
    { D := D
      V₀ := V₀
      V₁ := V₁
      E₀ := E₀
      E₁ := E₁
      z := z
      F := F
      X := X
      Y := Y
      rate := rate₁
      C := 2 * CF + 2
      ρ := ρ
      Cs := CF
      K := K
      S := Sw
      S' := Sr
      legal := hg
      τ_pos := hτ
      τ_le := hτ1
      X_nonneg := hX
      Y_nonneg := hY
      rate_nonneg := hrate₁.le
      ρ_nonneg := hρ.le
      Cs_nonneg := hCF.le
      control := hF
      base₀ := hb₀
      base₁ := hb₁
      unit₀ := hu₀
      unit₁ := hu₁
      chord₀ := hc₀
      chord₁ := hc₁
      chart₀ := hV₀
      chart₁ := hV₁
      frames := frameBounds_of hb₀ hb₁ hCF.le hρ.le hτ1 hcon
      spins := spin_difference hCF.le hτ hτ1 hcon z
      K_one := hK1
      fine := by rw [htr]; exact hfine
      sum_weight := fun W => by
        have h := hSw g.coarse W
        simpa only [pow_zero, one_mul] using h
      sum_rate := fun W => by
        have h := hSr g.coarse W
        simpa only [pow_zero, one_mul] using h }
  have hrpos : 0 < r := lt_of_le_of_lt hR0 hrR
  have hsmall : 16 * CF * Real.exp (-ρ * (r / 2)) ≤ 1 := by
    have h1 : Real.log (16 * CF + 1) ≤ ρ * (r / 2) := by
      have h2 := mul_le_mul_of_nonneg_left hrR.le (show 0 ≤ ρ / 2 by positivity)
      have h3 : ρ / 2 * R₀ = Real.log (16 * CF + 1) := by
        rw [hR₀]
        field_simp
      linarith
    have h4 := (Real.log_le_iff_le_exp (by positivity)).mp h1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have hnear (j : Fin m) :
      (siteDist (blockLabel g (I i)) (blockLabel g (I j)) : ℝ) ≤ r / 4 := by
    have h := ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) i j
    exact (Nat.cast_le.mpr h).trans hdr.le
  have hfar := P.far_case I v hv hm1 hm7 i hrpos hsmall hnear (κ := κ) (min_le_left _ _)
    (min_le_right _ _)
  change _ ≤ Pair.farConstant g.L d rate₁ CF (2 * CF + 2) K Sw Sr * (X + Y) *
    cutLoss D.tests.τ z I * Real.exp (-κ * r) at hfar
  rw [hgL, ← hCfar] at hfar
  refine hfar.trans ?_
  have hexp : Real.exp (-κ * r) ≤
      Real.exp (-rate * (diameter (blockLabel g ∘ I) + r)) := by
    have hrk : rate ≤ κ / 4 := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right hrk (add_nonneg hdiam0 hr0)
    have h2 := mul_le_mul_of_nonneg_left (show (diameter (blockLabel g ∘ I) : ℝ) + r ≤ 4 * r by
      linarith) (show 0 ≤ κ / 4 by linarith)
    rw [Real.exp_le_exp]
    linarith
  have hXY : 0 ≤ X + Y := add_nonneg hX hY
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hXY) hcut) hexp (Real.exp_nonneg _)
    (mul_nonneg (mul_nonneg hC0.le hXY) hcut)

end SigmaModel.SpinLiftDifference
