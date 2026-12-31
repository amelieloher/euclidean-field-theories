module

public import SigmaModel.Proofs.Exp.BondTerms.Kernel
public import SigmaModel.Proofs.Exp.BondTerms.CoarseGeometry
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# Exponential error in the defect row on the plane (L1407–L1410)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsFold ObsTorus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[expose] def planeDiff (v : Lattice → E) (e : EdgeOf Lattice) : E :=
  v (e.1 + unitStep e.2) - v e.1

@[expose] noncomputable def planeD (c₀ : ℝ) (R : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (v : Lattice → E) (r : RowOf Lattice) : E :=
  if r.1 = 0 then √c₀ • planeDiff v r.2 else action R (planeDiff v) r.2

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem planeDiff_le {v : Lattice → E} {d : ℝ} (hv : ∀ x, ‖v x‖ ≤ d)
    (e : EdgeOf Lattice) : ‖planeDiff v e‖ ≤ 2 * d := by
  unfold planeDiff
  exact (norm_sub_le _ _).trans (by linarith [hv (e.1 + unitStep e.2), hv e.1])

omit [CompleteSpace E] in
private theorem action_grad (v : Lattice → E) (e : EdgeOf Lattice) :
    action (gradKer unitStep) v e = planeDiff v e := by
  classical
  have hne : e.1 + unitStep e.2 ≠ e.1 := by
    intro h
    have he := congrFun h e.2
    simp [unitStep] at he
  unfold action
  rw [tsum_eq_sum (s := {e.1 + unitStep e.2, e.1})]
  · simp [Finset.sum_insert, hne, hne.symm, gradKer, planeDiff, sub_eq_add_neg]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [gradKer, hx.1, hx.2]

theorem planeD_eq {R : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hR : AbsBound R) (c₀ : ℝ) {v : Lattice → E} {d : ℝ}
    (hd : 0 ≤ d) (hv : ∀ x, ‖v x‖ ≤ d) (r : RowOf Lattice) :
    planeD c₀ R v r = action (rowKer unitStep c₀ R) v r := by
  by_cases hr : r.1 = 0
  · rw [planeD, ite_eq_left hr, ← action_grad]
    unfold action rowKer
    simp only [hr, ite_true]
    have hsum := ((grad_abs.row r.2).mul_right d).of_norm_bounded
      (f := fun x => gradKer unitStep r.2 x • v x) fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)
    rw [← hsum.tsum_const_smul]
    exact tsum_congr (fun x => (smul_smul _ _ _))
  · rw [planeD, ite_eq_right hr]
    have he : planeDiff v = action (gradKer unitStep) v :=
      funext fun e => (action_grad v e).symm
    rw [he, action_comp hR grad_abs hd hv]
    unfold action
    exact tsum_congr fun x => by simp [rowKer, hr]

omit [CompleteSpace E] in
theorem planeD_le {R : EdgeOf Lattice → EdgeOf Lattice → ℝ} {b c₀ d : ℝ}
    (hR : RowLe R b) (hb : 0 ≤ b) (hd : 0 ≤ d) {v : Lattice → E}
    (hv : ∀ x, ‖v x‖ ≤ d) (r : RowOf Lattice) :
    ‖planeD c₀ R v r‖ ≤ (2 * (1 + √c₀ + b)) * d := by
  unfold planeD
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ √c₀ * (2 * d) := mul_le_mul_of_nonneg_left (planeDiff_le hv _) (Real.sqrt_nonneg _)
      _ ≤ _ := by nlinarith only [mul_nonneg hd (show 0 ≤ 1 + b by linarith)]
  · exact (action_le hR (by positivity) (planeDiff_le hv) _).trans
      (by nlinarith only [mul_nonneg hd (show 0 ≤ 1 + √c₀ by positivity)])

theorem planeD_error {R R' : EdgeOf Lattice → EdgeOf Lattice → ℝ} {b e c₀ d : ℝ}
    (hR : RowLe R b) (hR' : RowLe R' b) (he : RowLe (fun x y => R' x y - R x y) e)
    (he₀ : 0 ≤ e) (hd : 0 ≤ d) {v : Lattice → E}
    (hv : ∀ x, ‖v x‖ ≤ d) (r : RowOf Lattice) :
    ‖planeD c₀ R' v r - planeD c₀ R v r‖ ≤ 2 * e * d := by
  unfold planeD
  split_ifs
  · simp [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he₀) hd]
  · rw [action_congr_sub hR' hR (by positivity : 0 ≤ 2 * d) (planeDiff_le hv)]
    exact (action_le he (by positivity) (planeDiff_le hv) _).trans_eq (by ring)

theorem root_cut_rows {O : StepOps Lattice Lattice} {g : StepGrid} {c b s : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (hO : O.IsBounded g c b) :
    RowLe O.root' b ∧ RowLe (O.cut g s).root' b ∧
      RowLe (fun e f => (O.cut g s).root' e f - O.root' e f)
        (b * Real.exp (-c * (s / g.side - 2))) := by
  have h := rowLe_of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.root'
  refine ⟨h, h.cut _, ?_⟩
  apply cut_error_row hc hO.root'
  intro e f hs
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have h := hs.trans_le (root_place_le hg e f)
  have h' : s / (g.side : ℝ) < euclNorm (e.1 - f.1) + 2 :=
    (div_lt_iff₀ hl).mpr (by rwa [mul_comm])
  linarith

theorem defect_cut_rows {O : StepOps Lattice Lattice} {g : StepGrid} {c b s : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (hO : O.IsBounded g c b) :
    RowLe O.isoN b ∧ RowLe (O.cut g s).isoN b ∧
      RowLe (fun h r => (O.cut g s).isoN h r - O.isoN h r)
        (b * Real.exp (-c * (s / g.side - 2))) := by
  have h := rowLe_of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.isoN
  refine ⟨h, h.cut _, ?_⟩
  apply cut_error_row hc hO.isoN
  intro e f hs
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have h := hs.trans_le (defect_place_le hg e f)
  have h' : s / (g.side : ℝ) < euclNorm (defectBase e - rowSite f) + 2 :=
    (div_lt_iff₀ hl).mpr (by rwa [mul_comm])
  change s / (g.side : ℝ) - 2 ≤ euclNorm (defectBase e - rowSite f)
  linarith

theorem plane_defect_le {O : StepOps Lattice Lattice} {g : StepGrid} {c c₀ b s d : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hO : O.IsBounded g c b) (hex : O.IsExact unitStep unitStep c₀)
    {v : Lattice → E} (hv : ∀ x, ‖v x‖ ≤ d) (h : RowOf Lattice ⊕ Lattice) :
    ‖action (O.cut g s).isoN (planeD c₀ (O.cut g s).root' v) h‖ ≤
      b * (2 * b + 2 * (1 + √c₀ + b)) * Real.exp (-c * (s / g.side - 2)) * d := by
  obtain ⟨hR, hRc, hRe⟩ := root_cut_rows (s := s) hg hc hO
  obtain ⟨hN, hNc, hNe⟩ := defect_cut_rows (s := s) hg hc hO
  have hRa := AbsBound.of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.root'
  have hNa := AbsBound.of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.isoN
  have hDa := row_abs c₀ hRa
  have hzero : action O.isoN (planeD c₀ O.root' v) h = 0 := by
    have he : planeD c₀ O.root' v = action (rowKer unitStep c₀ O.root') v :=
      funext (planeD_eq hRa c₀ hd hv)
    rw [he, action_comp hNa hDa hd hv]
    have hz : kerMul O.isoN (rowKer unitStep c₀ O.root') = fun _ _ => 0 :=
      funext fun x => funext (hex.isoN_zero x)
    rw [hz, action_zero]
  let t := Real.exp (-c * (s / g.side - 2))
  let D := 2 * (1 + √c₀ + b)
  have hD : 0 ≤ D := by positivity
  have ha : 0 ≤ b * t := by positivity
  have herr := action_approx hNc hN hNe (f := planeD c₀ (O.cut g s).root' v)
    (g := planeD c₀ O.root' v) (t := 2 * (b * t) * d) (e := D * d)
    (by positivity) (by positivity) (planeD_error hR hRc hRe ha hd hv)
    (planeD_le hR hb hd hv) (fun r => by
      have hh := planeD_le (c₀ := c₀) hRc hb hd hv r
      exact hh.trans (le_add_of_nonneg_left (by positivity))) h
  rw [hzero, sub_zero] at herr
  exact herr.trans_eq (by dsimp [D, t]; ring)

end SigmaModel.BondTerms
