module

public import SigmaModel.Proofs.Del.SliceBalls.Endpoint
public import SigmaModel.Proofs.Del.SliceBalls.JumpEstimate
import SigmaModel.Proofs.Ends.Weights.Compare

/-! `DelSliceBalls`, P2:L3927–3944. Weighted path comparison on a single exterior fibre. -/

public section

namespace SigmaModel.DelSliceBalls

open Compact Del Grad Hist MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

private def pathConstant (N K : ℕ) (a c k : ℝ≥0∞) : ℝ≥0∞ :=
  6 ^ N * (6 ^ K * (6 * a * c⁻¹ ^ 2) + 6 * k⁻¹ * (a * c⁻¹ + 1))

private def coverConstant (N K M : ℕ) (a c k : ℝ≥0∞) : ℝ≥0∞ :=
  M ^ 2 * (3 * (pathConstant N K a c k + 2 * (a * c⁻¹)))

private theorem combine_jump_terms (a c k g j Z W : ℝ≥0∞) :
    6 * k⁻¹ * (a * c⁻¹ * Z * g + (Z * W) * j) ≤
      (6 * k⁻¹ * (a * c⁻¹ + 1)) * (Z * (g + W * j)) := by
  calc
    _ ≤ 6 * k⁻¹ * ((a * c⁻¹ + 1) * (Z * g) + (a * c⁻¹ + 1) * (Z * W * j)) := by
      apply mul_le_mul_right
      rw [mul_assoc (a * c⁻¹)]
      exact add_le_add (mul_le_mul_left le_self_add _) ((one_mul _).symm.le.trans
        (mul_le_mul_left le_add_self _))
    _ = _ := by ring

private theorem exp_split (F : FibreBounds R) (a d : ℝ) :
    F.expFactor (a + d) = F.expFactor a * F.expFactor d := by
  unfold FibreBounds.expFactor
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem fibre_path_bound (F : FibreBounds R)
    {ψ : ℝ → ℝ} {D s length : ℝ} {frame : Sph 3 → Sph 3}
    {faces : Finset (Site R R)} {N K : ℕ} (hK : 0 < K) (hKl : length ≤ K * (F.r / 2))
    {k : ℝ≥0∞}
    (jump : ∀ u v M, agreesOff F.patch F.exterior u → agreesOff F.patch F.exterior v →
      marginAt F.tests F.patch F.δ u → marginAt F.tests F.patch F.δ v →
      F.E u ≤ M + 4 * F.eps → F.E v ≤ M + 4 * F.eps →
      profileJump ψ D s frame faces F.E M F.eps F.δ u v →
      F.density (M - F.eps) * sqDist (F.average u) (F.average v) ≤
        6 * k⁻¹ * (F.poincare * F.cap⁻¹ * F.expFactor (7 * F.eps) * F.G +
          F.expFactor (7 * F.eps - 4 * Real.pi) *
            insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces))
    {q v : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hp : BallPath F.tests F.patch faces F.U ψ D s frame F.eps F.δ length N q v) :
    F.density (max (F.E q) (F.E v) - F.eps) * sqDist (F.average q) (F.average v) ≤
      pathConstant N K F.poincare F.cap k * (F.expFactor (7 * F.eps) *
        (F.G + F.expFactor (-4 * Real.pi) *
          insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces)) := by
  let J := insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces
  let bulk := F.expFactor (7 * F.eps) * (F.G + F.expFactor (-4 * Real.pi) * J)
  let C₁ := 6 * F.poincare * F.cap⁻¹ ^ 2
  let C₂ := 6 * k⁻¹ * (F.poincare * F.cap⁻¹ + 1)
  let M := max (F.E q) (F.E v)
  have hnear (a b : Spins R 3) (ha : agreesOff F.patch F.exterior a)
      (hb : agreesOff F.patch F.exterior b)
      (hma : marginAt F.tests F.patch F.δ a) (hmb : marginAt F.tests F.patch F.δ b)
      (hEa : F.E a ≤ M + 4 * F.eps) (hEb : F.E b ≤ M + 4 * F.eps)
      (hab : dist a b ≤ F.r / 2) :
      F.density (M - F.eps) * sqDist (F.average a) (F.average b) ≤ C₁ * bulk := by
    have h := F.nearby_average ha hb hma hmb hab (H := M - F.eps) (l := 7 * F.eps)
      (by linarith [F.eps_pos]) (by linarith [F.eps_pos])
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_right (mul_le_mul_right le_self_add _) _)
  have hjump (a b : Spins R 3) (ha : agreesOff F.patch F.exterior a)
      (hb : agreesOff F.patch F.exterior b)
      (hma : marginAt F.tests F.patch F.δ a) (hmb : marginAt F.tests F.patch F.δ b)
      (hEa : F.E a ≤ M + 4 * F.eps) (hEb : F.E b ≤ M + 4 * F.eps)
      (hab : profileJump ψ D s frame faces F.E M F.eps F.δ a b) :
      F.density (M - F.eps) * sqDist (F.average a) (F.average b) ≤ C₂ * bulk := by
    have h := jump a b M ha hb hma hmb hEa hEb hab
    rw [show 7 * F.eps - 4 * Real.pi = 7 * F.eps + (-4 * Real.pi) by ring, exp_split] at h
    exact h.trans (combine_jump_terms ..)
  refine (path_sqDist hq hp hK hKl F.r_pos F.average hnear hjump).trans_eq ?_
  change 6 ^ N * (6 ^ K * (C₁ * bulk) + C₂ * bulk) = pathConstant N K _ _ _ * bulk
  unfold pathConstant
  rw [← mul_assoc (6 ^ K), ← add_mul, ← mul_assoc]

private theorem fibre_final (F : FibreBounds R)
    {ψ : ℝ → ℝ} {D s length : ℝ} {frame : Sph 3 → Sph 3}
    {faces : Finset (Site R R)} {N K M : ℕ} (S : Finset (Spins R 3)) (hS : S.card ≤ M)
    (hc : ∀ q, agreesOff F.patch F.exterior q → ∃ a ∈ S, q ∈ ball a (F.r / 3))
    (ν : Measure (Spins R 3 × Spins R 3)) (hfst : ν.map Prod.fst ≤ F.μ)
    (hsnd : ν.map Prod.snd ≤ F.μ)
    (hext : ∀ᵐ z ∂ν, agreesOff F.patch F.exterior z.1 ∧ agreesOff F.patch F.exterior z.2)
    (hpaths : ∀ᵐ z ∂ν, BallPath F.tests F.patch faces F.U ψ D s frame F.eps F.δ length N
      z.1 z.2)
    {k : ℝ≥0∞}
    (hpath : ∀ q v, agreesOff F.patch F.exterior q →
      BallPath F.tests F.patch faces F.U ψ D s frame F.eps F.δ length N q v →
      F.density (max (F.E q) (F.E v) - F.eps) * sqDist (F.average q) (F.average v) ≤
        pathConstant N K F.poincare F.cap k * (F.expFactor (7 * F.eps) *
          (F.G + F.expFactor (-4 * Real.pi) *
            insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces))) :
    pairCost F.f ν ≤ coverConstant N K M F.poincare F.cap k * (F.expFactor (7 * F.eps) *
      (F.G + F.expFactor (-4 * Real.pi) * insertionCostOn ψ D s frame
        (baseSite D s) F.μ F.f faces)) := by
  let bulk := F.expFactor (7 * F.eps) * (F.G + F.expFactor (-4 * Real.pi) *
    insertionCostOn ψ D s frame (baseSite D s) F.μ F.f faces)
  have h := F.pairCost_cover S hS hc ν hfst hsnd hext hpaths (fun q v hq _ hp => hpath q v hq hp)
  have hV : F.poincare * F.cap⁻¹ * F.expFactor (2 * F.eps) * F.G ≤
      (F.poincare * F.cap⁻¹) * bulk := by
    rw [mul_assoc (F.poincare * F.cap⁻¹)]
    refine mul_le_mul_right ((mul_le_mul_left (F.expFactor_mono (by linarith [F.eps_pos])) _).trans
      (mul_le_mul_right le_self_add _)) _
  refine h.trans ((mul_le_mul_right (mul_le_mul_right (add_le_add_right
    (mul_le_mul_right hV 2) _) 3) _).trans_eq ?_)
  change M ^ 2 * (3 * (pathConstant N K F.poincare F.cap k * bulk +
    2 * (F.poincare * F.cap⁻¹ * bulk))) = coverConstant N K M F.poincare F.cap k * bulk
  unfold coverConstant
  rw [← mul_assoc 2, ← add_mul]
  ac_rfl

end

end SigmaModel.DelSliceBalls

namespace SigmaModel

open Compact Del Grad Hist MeasureTheory Metric Set DelSliceBalls
open scoped ENNReal

noncomputable section

theorem DelSliceBalls.proof : DelSliceBalls.Stmt := by
  intro t ht C rate hC _ ψ hψ D s hD hs frame hf eps δ length N radius heps hδ _
  let nPatch := (2 * radius + 1) ^ 2
  obtain ⟨r, hr, hr₁, hrδ, hosc⟩ := exists_energy_radius t ht hC heps hδ nPatch
  obtain ⟨c, hc₀, hc₁, hcap⟩ := product_ball_mass nPatch (r := r / 2) (by positivity) (by linarith)
  obtain ⟨Cp, hCp, hp⟩ := local_variance nPatch hr hr₁
  obtain ⟨k, hk₀, hk₁, hj⟩ := uniform_jump_average hψ hD hs hr nPatch
  obtain ⟨M, _, hcover⟩ := fibre_cover nPatch (r := r / 3) (by positivity)
  let K := Nat.ceil (length / (r / 2)) + 1
  have hK : 0 < K := by dsimp [K]; omega
  have hKl : length ≤ (K : ℝ) * (r / 2) :=
    (div_le_iff₀ (by positivity : 0 < r / 2)).mp
      ((Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith))
  let a := ENNReal.ofReal (2 * Cp)
  let C₀ := coverConstant N K M a c k
  have hfin : 1 + C₀ ≠ ∞ := by
    unfold C₀ coverConstant pathConstant a
    have hc := ENNReal.inv_ne_top.mpr hc₀
    have hk := ENNReal.inv_ne_top.mpr hk₀
    finiteness
  have hpos : 0 < (1 + C₀ : ℝ≥0∞) := one_pos.trans_le le_self_add
  let B := (1 + C₀).toReal
  have hB : 0 < B := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨B, hB, ?_⟩
  intro R _ _ hside b U hb hU hZ _ o faces hfaces e ν μ P hfst hsnd hext hpaths f hfm hfb hfs
  have hP : P.card ≤ nPatch := CompactReplacementWeights.card_ball_le o radius
  let F : FibreBounds R :=
    { tests := t
      b := b
      U := U
      patch := P
      exterior := e
      f := f
      eps := eps
      δ := δ
      r := r
      cap := c
      poincare := a
      b_nonneg := by linarith
      eps_pos := heps
      r_pos := hr
      r_small := by linarith
      Z_pos := hZ
      cap_ne_zero := hc₀
      cap_ne_top := hc₁
      f_meas := hfm
      oscillation := fun q v => hosc R U rate hU P q v hP
      ball_mass := fun q hq => by
        rw [area_ball_eq hq]
        exact hcap P (by simpa) _
      ball_variance := fun q hq hm => by
        exact hp R P hP e q t.τ hq (fun v _ hv =>
          (hm v ((dist_comm _ _).trans_lt (hv.trans_lt (by linarith)))).1) f hfm hfb hfs }
  obtain ⟨S, hS, hcS⟩ := hcover R P hP e
  have hjF := hj R hside F rfl hP frame hf faces hfaces
  have hbound := fibre_final F (K := K) S hS hcS ν hfst hsnd hext hpaths
    (fun q v hq hqv => fibre_path_bound F hK hKl hjF hq hqv)
  refine hbound.trans ?_
  have hBof : ENNReal.ofReal B = 1 + C₀ := ENNReal.ofReal_toReal hfin
  rw [ENNReal.ofReal_mul hB.le, hBof, mul_assoc]
  have heq : F.expFactor (-4 * Real.pi) = ENNReal.ofReal (Real.exp (-4 * Real.pi * b)) := by
    unfold FibreBounds.expFactor
    congr 2
    change b * (-4 * Real.pi) = _
    ring
  rw [← heq]
  change C₀ * (F.expFactor (7 * eps) * _) ≤ (1 + C₀) *
    (ENNReal.ofReal (Real.exp (7 * eps * b)) * _)
  rw [show (7 * eps * b) = b * (7 * eps) by ring]
  exact mul_le_mul_left le_add_self _

end

end SigmaModel

