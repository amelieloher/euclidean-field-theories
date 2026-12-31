module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Cost.LiftOne.Collar
public import SigmaModel.Proofs.Cost.LiftOne.Geometry
public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Cost.LabelOne.Geometry
public import SigmaModel.Proofs.Cost.ExteriorTwo.CutoffGeometry

/-! # The enlarged middle half and the full lift collar (L7521, L7534–L7538). -/

public section

open scoped Matrix

namespace SigmaModel.PointReturn

open CostLiftOne

/-- The Euclidean quotient distance is at most twice the cyclic maximum distance. -/
theorem dist_le_max {R : ℕ} [NeZero R] (x y : Site R R) :
    (Periods.square R R).dist x y ≤ 2 * (siteMaxDist x y : ℝ) := by
  let z : Lattice := ![(y.1-x.1).valMinAbs, (y.2-x.2).valMinAbs]
  have hz : (Periods.square R R).proj z = y-x := by
    apply Prod.ext <;> simp [z, Periods.square, ZMod.coe_valMinAbs]
  have h := ObsTorus.dist_le (Periods.square R R) hz
  have h₀ : |(z 0 : ℝ)| ≤ (siteMaxDist x y : ℝ) := by
    rw [show z 0 = (y.1-x.1).valMinAbs from rfl]
    have h' : (y.1-x.1).valMinAbs.natAbs ≤ siteMaxDist x y := by
      rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
      exact le_max_left _ _
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h'
  have h₁ : |(z 1 : ℝ)| ≤ (siteMaxDist x y : ℝ) := by
    rw [show z 1 = (y.2-x.2).valMinAbs from rfl]
    have h' : (y.2-x.2).valMinAbs.natAbs ≤ siteMaxDist x y := by
      rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
      exact le_max_right _ _
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h'
  refine h.trans ?_
  unfold euclNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h₀ 2,
    pow_le_pow_left₀ (abs_nonneg _) h₁ 2, sq_abs ((z 0 : ℝ)), sq_abs ((z 1 : ℝ))]

/-- All lifted collars, including the input support enlargement, fit inside the middle half
at a sufficiently large terminal stiffness. -/
theorem collar_room (n L : ℕ) (hL : 2 ≤ L) (M C : ℝ) (hM : 0 ≤ M) (hC : 1 ≤ C) :
    ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ (j J : ℕ) (β : ℝ) (b B : ℕ → ℝ),
        ScaleBounds n L J β M b B → j < J → B₀ ≤ B J →
        ∀ Pper : ℝ, 31 ≤ Pper → B j ^ Pper ≤ (L : ℝ)^(J-j) →
        ∀ i ≤ j,
          (⌈C * (L : ℝ)^i * (1+Real.log (B i))^18⌉₊ : ℝ) +
            22 * (L : ℝ)^i * spinRadius 1 (b i) + 2 * (L : ℝ)^i ≤
            (L : ℝ)^J / 4 := by
  obtain ⟨T, hT, hperiod⟩ := period_size n L hL M hM
  let K := 4*(C*3^18+50)+2
  let B₀ := 2 + T + 2*M + Real.exp K
  have hK : 1 ≤ K := by dsimp [K]; nlinarith
  refine ⟨B₀, by dsimp [B₀]; linarith [Real.exp_pos K], ?_⟩
  intro j J β b B S hj hB Pper hP hmar i hi
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hb : Real.exp K ≤ b i := by
    linarith [S.b_lower (hi.trans hj.le)]
  have hlog : K ≤ Real.log (b i) := by
    rw [← Real.log_exp K]
    exact Real.log_le_log (Real.exp_pos _) hb
  have hlog1 : 1 ≤ Real.log (b i) := hK.trans hlog
  have hBcomp : B i ≤ 2*b i := by
    have hb' := S.b_lower (hi.trans hj.le)
    dsimp [B₀] at hB
    linarith [(abs_le.mp (S.close i (hi.trans hj.le))).1, Real.exp_pos K]
  have hbpos : 0 < b i := by linarith [S.nominal i (hi.trans hj.le)]
  have hBpos : 0 < B i := by linarith [S.strength i (hi.trans hj.le)]
  have hlogB : 1+Real.log (B i) ≤ 3*Real.log (b i) := by
    have h := Real.log_le_log hBpos hBcomp
    rw [Real.log_mul (by norm_num) hbpos.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hσ : 0 ≤ 1+Real.log (B i) :=
    by linarith [Real.log_nonneg (S.strength i (hi.trans hj.le))]
  have hpow := pow_le_pow_left₀ hσ hlogB 18
  rw [mul_pow] at hpow
  have hrad : (spinRadius 1 (b i) : ℝ) ≤ Real.log (b i)^10+1 := by
    unfold spinRadius
    simp only [one_mul, Nat.ceil_natCast]
    exact (Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)).le
  have hc : (⌈C*(L : ℝ)^i*(1+Real.log (B i))^18⌉₊ : ℝ) ≤
      C*(L : ℝ)^i*(1+Real.log (B i))^18+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hperiod' := hperiod J j β b B S hj.le (by dsimp [B₀] at hB; linarith [Real.exp_pos K])
    Pper hP hmar i hi
  have hLp : 1 ≤ (L : ℝ)^i := one_le_pow₀ hL'
  have h1 : 1 ≤ Real.log (b i)^18 := one_le_pow₀ hlog1
  have h10 : Real.log (b i)^10 ≤ Real.log (b i)^18 := pow_le_pow_right₀ hlog1 (by norm_num)
  have hKpow : 4*(C*3^18+50) ≤ Real.log (b i)^12 := by
    calc
      _ ≤ K := by dsimp [K]; linarith
      _ ≤ Real.log (b i) := hlog
      _ ≤ Real.log (b i)^12 := by
        simpa only [pow_one] using pow_le_pow_right₀ hlog1 (show 1 ≤ 12 by norm_num)
  calc
    _ ≤ (C*3^18+50) * (L : ℝ)^i * Real.log (b i)^18 := by
      have hpow' := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*(L : ℝ)^i by positivity)
      have hr' := mul_le_mul_of_nonneg_left hrad (show 0 ≤ 22*(L : ℝ)^i by positivity)
      have hh := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 22*(L : ℝ)^i by positivity)
      have hu := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 25*(L : ℝ)^i by positivity)
      nlinarith [hc, hpow', hr', hh, hu]
    _ ≤ (L : ℝ)^i * Real.log (b i)^30 / 4 := by
      rw [show (30:ℕ) = 12+18 by norm_num, pow_add]
      have h := mul_le_mul_of_nonneg_right hKpow
        (show 0 ≤ (L : ℝ)^i * Real.log (b i)^18 by positivity)
      linarith
    _ ≤ (L : ℝ)^J / 4 := by
      have h := mul_le_mul_of_nonneg_left hperiod' (show 0 ≤ (L : ℝ)^i by positivity)
      rw [← pow_add, Nat.add_sub_of_le (hi.trans hj.le)] at h
      linarith

/-- A descendant of an active input cell lies inside the prescribed lift collar. -/
theorem descendant_collar {L i Jhist s : ℕ} {t : ℕ → ℕ} [∀ j, NeZero (t j)]
    {φ : ℝ → ℝ} (hL : 0 < L) (hc : (rectChain t t).IsCompatible
      (fun _ => ordinaryGrid φ L) Jhist) (hi : i ≤ Jhist) (hs : 4 ∣ s)
    (y : (rectChain t t).Grp i) (x : Site (t 0) (t 0))
    (hx : owner (φ := φ) (L := L) i x = y) {r w : ℕ}
    (hz : ∃ z ∈ pointMiddle (0 : Site (t 0) (t 0)) s, siteMaxDist
      ((rectChain t t).per 0 |>.proj ((L ^ i : ℤ) • ((rectChain t t).per i).lift y)) z ≤ r)
    (hroom : (w : ℝ) + 2*r + 2*(L:ℝ)^i ≤ (s:ℝ)/4) :
    x ∈ square ((w : ZMod (t 0)), (w : ZMod (t 0))) (s-2*w) := by
  let X := rectChain t t
  let e : X.Grp i ≃ X.Grp (0+i) := Equiv.cast (congrArg X.Grp (Nat.zero_add i).symm)
  let g := fun _ : ℕ => ordinaryGrid φ L
  let a := (X.per 0).proj ((L ^ i : ℤ) • (X.per i).lift y)
  have hcell : x ∈ X.liftResamplingSites g i {e y} := by
    simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    apply e.symm.injective
    change owner (φ := φ) (L := L) i x = e.symm (e y)
    simpa using hx
  rw [CostLabelOne.resampling_square hL hc i hi] at hcell
  have hcorner : (X.per 0).proj ((ordinaryGrid φ (L ^ i)).mat *ᵥ
        (X.per (0+i)).lift (e y)) = a := by
    rw [LiftBandFine.ordinary_mat]
    have hc' (k l : ℕ) (h : k = l) (z : X.Grp k) :
        (X.per l).lift (cast (congrArg X.Grp h) z) = (X.per k).lift z := by
      subst l
      rfl
    have hh : (X.per (0+i)).lift (e y) = (X.per i).lift y :=
      hc' i (0+i) (Nat.zero_add i).symm y
    rw [hh]
    congr 1
  rw [hcorner] at hcell
  have ha : a ∈ square a (L ^ i) :=
    CostTuples.mem_square_coords.mpr ⟨0, pow_pos hL _, 0, pow_pos hL _, by
      simp [CostTuples.squareCorner]⟩
  have hxa : (Periods.square (t 0) (t 0)).dist a x ≤ 2*(L : ℝ)^i :=
    (dist_le_max a x).trans (by
      gcongr
      exact_mod_cast CostExteriorTwo.square_diameter a a x ha hcell)
  obtain ⟨z, hz, hza⟩ := hz
  have hza' : (Periods.square (t 0) (t 0)).dist z a ≤ 2*r := by
    rw [ObsEnergy.dist_symm]
    exact (dist_le_max a z).trans (by gcongr)
  have hdz := (ObsEnergy.dist_triangle (Periods.square (t 0) (t 0)) z a x).trans
    (add_le_add hza' hxa)
  have hmid : z ∈ square ((0 : Site (t 0) (t 0)) +
      (((s/4 : ℕ) : ZMod (t 0)), ((s/4 : ℕ) : ZMod (t 0)))) (s-2*(s/4)) := by
    have he : s / 2 = s - 2*(s/4) := by omega
    simpa [pointMiddle, he] using hz
  have hquarter : ((s/4 : ℕ) : ℝ) = (s : ℝ)/4 := by
    have he : s = 4*(s/4) := by omega
    conv_rhs => rw [he]
    push_cast
    ring
  have hcx : (Periods.square (t 0) (t 0)).dist z x + (w:ℝ) ≤ (s/4 : ℕ) := by
    rw [hquarter]
    linarith
  simpa using square_collar (0 : Site (t 0) (t 0)) x z hmid hcx

end SigmaModel.PointReturn
