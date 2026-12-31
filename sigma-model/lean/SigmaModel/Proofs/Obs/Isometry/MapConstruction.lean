module

public import SigmaModel.Proofs.Obs.Isometry.StepMirror
public import SigmaModel.Proofs.Obs.Isometry.RootFamily
public import SigmaModel.Proofs.Obs.Isometry.ScalarRoot
public import SigmaModel.Proofs.Obs.Isometry.DefectCorrection

/-!
# Construction of the maps from the scalar transverse defect
(Isometry, L996–L1011).
-/

public section
namespace SigmaModel.ObsIsometry

open Bg ObsFold ObsEdgeLift
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

def deltaCoef : Lattice → ℝ := fun z => if z = 0 then 1 else 0

theorem delta_kernel : convKer deltaCoef = kerOne := by
  funext x y
  simp [convKer, deltaCoef, kerOne, sub_eq_zero, eq_comm]

theorem delta_bound (a : ℝ) : FormDistLe deltaCoef 0 a 1 := by
  classical
  intro S
  by_cases h : (0 : Lattice) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 h]
    · simp [deltaCoef, euclNorm]
    · intro z hz h0; simp [deltaCoef, h0]
  · rw [Finset.sum_eq_zero fun z hz => by
      have hn : z ≠ 0 := fun he => h (he ▸ hz)
      simp [deltaCoef, hn]]
    norm_num

theorem form_dist_add {f f' g g' : Lattice → ℝ} {a B C : ℝ}
    (h : FormDistLe f f' a B) (h' : FormDistLe g g' a C) :
    FormDistLe (f + g) (f' + g') a (B + C) := by
  intro S
  calc
    _ ≤ ∑ z ∈ S, (Real.exp (a * euclNorm z) * |f z - f' z| +
        Real.exp (a * euclNorm z) * |g z - g' z|) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simp only [Pi.add_apply]
      rw [show f z + g z - (f' z + g' z) = (f z - f' z) + (g z - g' z) by ring]
      exact abs_add_le _ _
    _ ≤ B + C := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (h S) (h' S)

theorem form_dist_scale {f f' : Lattice → ℝ} {a B : ℝ}
    (h : FormDistLe f f' a B) (s : ℝ) :
    FormDistLe (s • f) (s • f') a (|s| * B) := by
  intro S
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  simp_rw [mul_left_comm (Real.exp _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h S) (abs_nonneg _)

namespace DefectFamily
variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : DefectFamily A p a B)

@[expose] def a₂ (lam : ℝ) (first : Bool) (s : StepInput A p a B) : Lattice → ℝ :=
  d.acoef s + lam • deltaCoef - (if first then 0 else lam) • d.vcoef s

theorem a₂_even (ha : 0 ≤ a) (lam : ℝ) (first : Bool) (s : StepInput A p a B) :
    ∀ z, d.a₂ lam first s (-z) = d.a₂ lam first s z := by
  intro z
  change d.acoef s (-z) + lam * deltaCoef (-z) -
    (if first then 0 else lam) * d.vcoef s (-z) = _
  rw [d.a_even s ha, d.v_even s]
  cases first <;> simp [a₂, deltaCoef]

theorem a₂_turn (lam : ℝ) (first : Bool) (s : StepInput A p a B) :
    ∀ z, d.a₂ lam first s (quarterTurn z) = d.a₂ lam first s z := by
  intro z
  have he : quarterTurn z = 0 ↔ z = 0 := by
    constructor
    · intro h
      have hh := congrArg quarterTurn h
      rw [ObsEdgeLift.turn_twice] at hh
      have h0 : quarterTurn 0 = 0 := by funext i; fin_cases i <;> simp [quarterTurn]
      rwa [h0, neg_eq_zero] at hh
    · rintro rfl
      funext i; fin_cases i <;> simp [quarterTurn]
  change d.acoef s (quarterTurn z) + lam * deltaCoef (quarterTurn z) -
    (if first then 0 else lam) * d.vcoef s (quarterTurn z) = _
  rw [d.a_turn s, d.v_turn s]
  cases first <;> simp [a₂, deltaCoef, he]

theorem a₂_swap (lam : ℝ) (first : Bool) {s s' : StepInput A p a B} (h : MirrorInput s s') :
    ∀ z, d.a₂ lam first s' (swapAxes z) = d.a₂ lam first s z := by
  intro z
  change d.acoef s' (swapAxes z) + lam * deltaCoef (swapAxes z) -
    (if first then 0 else lam) * d.vcoef s' (swapAxes z) = _
  rw [d.a_swap h, d.v_swap h]
  cases first <;> simp [a₂, deltaCoef, swapAxes_eq_zero]

theorem a₂_bound {lam : ℝ} (hl : 0 ≤ lam) (first : Bool) (s : StepInput A p a B) :
    FormDistLe (d.a₂ lam first s) 0 d.b (d.M + lam + lam * d.N) := by
  have hside : (1 : ℝ) ≤ s.g.side := by exact_mod_cast s.grid.lawful.side_pos
  have h := form_dist_add (form_dist_add (d.a_bound s)
    (form_dist_scale (delta_bound d.b) lam))
    (form_dist_scale (d.v_bound s) (-(if first then 0 else lam)))
  have ht : |-(if first then (0 : ℝ) else lam)| ≤ lam := by
    cases first <;> simp [abs_of_nonneg hl, hl]
  have hN := d.N_pos
  have hh₀ : (d.acoef s + lam • deltaCoef + (-(if first then 0 else lam)) • d.vcoef s) =
      d.a₂ lam first s := by
    funext z
    simp only [a₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hh₀] at h
  simp only [smul_zero, add_zero, abs_of_nonneg hl, mul_one] at h
  refine form_dist_mono h le_rfl ?_
  
  have hL : (1 : ℝ) ≤ (s.g.side : ℝ)^2 := by nlinarith only [sq_nonneg ((s.g.side : ℝ) - 1), hside]
  have hh := div_le_self hN.le hL
  nlinarith only [mul_le_mul ht hh (by positivity : 0 ≤ d.N / (s.g.side : ℝ)^2) hl]

theorem a₂_positive {lam : ℝ} (hl : 2 * d.M + 2 ≤ lam)
    (first : Bool) (s : StepInput A p a B)
    (hside : d.N / (s.g.side : ℝ)^2 ≤ 1 / 2) :
    ∀ r : Fin 2 → ℝ, 1 ≤ (waveSymbol (d.a₂ lam first s) (realMomentum r)).re := by
  intro r
  have hp : realMomentum r ∈ momentumStrip (d.b / 2) :=
    real_mem_strip (half_pos d.b_pos) r
  have hA := waveSymbol_weighted d.b_pos (d.a_bound s)
  have hV := waveSymbol_weighted d.b_pos (d.v_bound s)
  have heA := hA.1.2.2 _ hp
  have heV := hV.1.2.2 _ hp
  have hδ : waveSymbol deltaCoef (realMomentum r) = 1 := by
    unfold waveSymbol
    rw [tsum_eq_single 0]
    · simp [deltaCoef]
    · intro z hz; simp [deltaCoef, hz]
  have hδs := (waveSymbol_weighted d.b_pos (delta_bound d.b)).2.1 _ hp
  let l := if first then (0 : ℝ) else lam
  have hw : waveSymbol (d.a₂ lam first s) (realMomentum r) =
      waveSymbol (d.acoef s) (realMomentum r) + (lam : ℂ) -
        (l : ℂ) * waveSymbol (d.vcoef s) (realMomentum r) := by
    unfold a₂ waveSymbol
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, sub_mul, add_mul, mul_assoc]
    rw [((hA.2.1 _ hp).of_norm.add (hδs.of_norm.mul_left (lam : ℂ))).tsum_sub
      ((hV.2.1 _ hp).of_norm.mul_left (l : ℂ)),
      (hA.2.1 _ hp).of_norm.tsum_add (hδs.of_norm.mul_left (lam : ℂ)),
      tsum_mul_left, tsum_mul_left]
    change waveSymbol (d.acoef s) (realMomentum r) + (lam : ℂ) *
      waveSymbol deltaCoef (realMomentum r) - _ = _
    rw [hδ, mul_one]
    rfl
  rw [hw]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have h₁ := (neg_le_abs (waveSymbol (d.acoef s) (realMomentum r)).re).trans
    ((Complex.abs_re_le_norm _).trans heA)
  have h₂ := (Complex.re_le_norm _).trans heV
  have hlam : 0 ≤ lam := by linarith [d.M_pos]
  have hlt : 0 ≤ l ∧ l ≤ lam := by cases first <;> simp [l, hlam]
  have hN := d.N_pos
  have hVn : 0 ≤ d.N / (s.g.side : ℝ)^2 := by positivity
  nlinarith only [h₁, hl, mul_le_mul_of_nonneg_left h₂ hlt.1,
    mul_le_mul hlt.2 hside hVn hlam]

end DefectFamily
end
end SigmaModel.ObsIsometry
