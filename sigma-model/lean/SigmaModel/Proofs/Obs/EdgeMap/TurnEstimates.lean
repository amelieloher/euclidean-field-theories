module

public import SigmaModel.Proofs.Obs.EdgeMap.TurnAverage
public import SigmaModel.Proofs.Obs.EdgeMap.SymmetryDistance

/-! Pointwise estimates after quarter-turn averaging, L982–L984. -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsEdgeLift

/-- Bounds of the entries and the first fine differences (in coarse units). -/
abbrev MapEstimate (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) (a M : ℝ) :=
  ∀ ds : List (Fin 2), ds.length ≤ 1 → ∀ x i f,
    |latticeDiff ds (fun z => K (z,i) f) x| ≤
      M/(g.side : ℝ)^(ds.length+1)*Real.exp (-a*(g.centreDist x f.1/g.side))

theorem MapEstimate.mono {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a b M N : ℝ} (h : MapEstimate g K a M) (hab : b ≤ a)
    (hM : 0 ≤ M) (hMN : M ≤ N) : MapEstimate g K b N := by
  intro ds hds x i f
  refine (h ds hds x i f).trans ?_
  exact mul_le_mul (div_le_div_of_nonneg_right hMN (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab)
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) (Real.exp_nonneg _)
    (div_nonneg (hM.trans hMN) (by positivity))

theorem MapEstimate.mean {g : StepGrid} {K L : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a M : ℝ} (hK : MapEstimate g K a M) (hL : MapEstimate g L a M) :
    MapEstimate g (mean K L) a M := by
  intro ds hds x i f
  have h (z : Lattice) : ObsEdgeMap.mean K L (z,i) f = (K (z,i) f+L (z,i) f)*(1/2) := by
    simp only [ObsEdgeMap.mean]
    ring
  simp only [h,latticeDiff_mul_const,latticeDiff_add,abs_mul]
  norm_num
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
    ((mul_le_mul_of_nonneg_right (add_le_add (hK ds hds x i f) (hL ds hds x i f))
      (by norm_num)).trans_eq (by ring))

theorem turnPull_value_abs (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (e f : EdgeOf Lattice) :
    |turnPull g K e f| = |K ((edgeTurn g.offset).equiv e) (turnEdge f)| := by
  rw [turnPull_apply,abs_mul,abs_mul]
  have hs (i : Fin 2) : |turnSign i| = 1 := by fin_cases i <;> norm_num [turnSign]
  rw [hs,hs,one_mul,one_mul,edgeTurn_apply]

theorem turnPull_diff_abs (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (x : Lattice) (i j : Fin 2) (f : EdgeOf Lattice) :
    |latticeDiff [j] (fun z => turnPull g K (z,i) f) x| =
      |latticeDiff [1-j] (fun z => K (z,1-i) (turnEdge f))
        (((edgeTurn g.offset).equiv (x,i)).1+shift j)| := by
  have hsign (i : Fin 2) : |turnSign i| = 1 := by fin_cases i <;> norm_num [turnSign]
  have hv (z : Lattice) : turnPull g K (z,i) f =
      turnSign i*turnSign f.2*K (quarterTurn z+shift i+g.offset,1-i) (turnEdge f) := by
    rw [turnPull_apply,turnEdge_eq (z,i)]
  have he' : ((edgeTurn g.offset).equiv (x,i)).1 = quarterTurn x+shift i+g.offset := by
    rw [edgeTurn_apply,turnEdge_eq]
  simp only [latticeDiff,hv,he',quarter_add]
  let z := quarterTurn x+shift i+g.offset
  have hz (j : Fin 2) : quarterTurn x+quarterTurn (unitStep j)+shift i+g.offset =
      z+quarterTurn (unitStep j) := by dsimp [z]; abel
  rw [hz,← mul_sub,abs_mul,abs_mul,hsign,hsign,one_mul,one_mul]
  have hj : j=0 ∨ j=1 := by omega
  rcases hj with rfl|rfl
  · change |K (z+quarterTurn (unitStep 0),1-i) (turnEdge f)-K (z,1-i) (turnEdge f)| =
      |K (z+0+unitStep 1,1-i) (turnEdge f)-K (z+0,1-i) (turnEdge f)|
    rw [show quarterTurn (unitStep 0) = unitStep 1 by decide,add_zero]
  · change |K (z+quarterTurn (unitStep 1),1-i) (turnEdge f)-K (z,1-i) (turnEdge f)| =
      |K (z+ -unitStep 0+unitStep 0,1-i) (turnEdge f)-
        K (z+ -unitStep 0,1-i) (turnEdge f)|
    rw [show quarterTurn (unitStep 1) = -unitStep 0 by decide,
      show z + -unitStep 0 + unitStep 0 = z by abel,abs_sub_comm]

theorem MapEstimate.turn {g : StepGrid} (hg : g.IsLawful)
    {K : EdgeOf Lattice → EdgeOf Lattice → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : MapEstimate g K a M) :
    MapEstimate g (turnPull g K) a (M*Real.exp (3*a)) := by
  intro ds hds x i f
  let e := (edgeTurn g.offset).equiv (x,i)
  have hdist := turn_edge_exp g hg ha (x,i) f
  cases ds with
  | nil =>
    change |turnPull g K (x,i) f| ≤ _
    rw [turnPull_value_abs]
    have he := h [] (by simp) e.1 e.2 (turnEdge f)
    refine he.trans ?_
    simp only [List.length_nil,zero_add,pow_one]
    have hE : Real.exp (2*a) ≤ Real.exp (3*a) := Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ (M/g.side)*(Real.exp (2*a)*Real.exp (-a*(g.centreDist x f.1/g.side))) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ ≤ (M/g.side)*(Real.exp (3*a)*Real.exp (-a*(g.centreDist x f.1/g.side))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _))
          (by positivity)
      _ = _ := by ring
  | cons j ds =>
    have hn : ds = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hds; omega)
    subst ds
    rw [turnPull_diff_abs]
    have h' := h [1-j] (by simp) (e.1+shift j) (1-i) (turnEdge f)
    have hshift : Real.exp (-a*(g.centreDist (e.1+shift j) (turnEdge f).1/g.side)) ≤
        Real.exp a*Real.exp (-a*(g.centreDist e.1 (turnEdge f).1/g.side)) := by
      have hj : j=0 ∨ j=1 := by omega
      rcases hj with rfl|rfl
      · simp only [shift,ite_true,add_zero]
        exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp ha)
      · simpa only [shift,Fin.zero_ne_one.symm,ite_false,sub_eq_add_neg] using
          fine_back_shift_exp hg ha e.1 (turnEdge f).1 0
    have hh := hshift.trans (mul_le_mul_of_nonneg_left hdist (Real.exp_nonneg _))
    refine h'.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
    simp only [List.length_cons,List.length_nil,zero_add]
    rw [show 3*a = a+2*a by ring,Real.exp_add]
    ring

theorem MapEstimate.turnAverage {g : StepGrid} (hg : g.IsLawful)
    {K : EdgeOf Lattice → EdgeOf Lattice → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : MapEstimate g K a M) :
    MapEstimate g (turnAverage g K) a (M*Real.exp (3*a)^3) := by
  have h1 := h.turn hg ha hM
  have h2 := h1.turn hg ha (by positivity)
  have h3 := h2.turn hg ha (by positivity)
  have he : 1 ≤ Real.exp (3*a) := Real.one_le_exp (by positivity)
  let N := M*Real.exp (3*a)^3
  have h0' := h.mono (b := a) (N := N) le_rfl hM
    (le_mul_of_one_le_right hM (one_le_pow₀ he))
  have h1' := h1.mono (b := a) (N := N) le_rfl (by positivity) (by
    dsimp [N]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_right₀ he (show 1 ≤ (3:ℕ) by decide)) hM)
  have h2' := h2.mono (b := a) (N := N) le_rfl (by positivity) (by
    dsimp [N]
    rw [show M*Real.exp (3*a)*Real.exp (3*a) = M*Real.exp (3*a)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (by decide)) hM)
  have h3' := h3.mono (b := a) (N := N) le_rfl (by positivity) (by dsimp [N]; ring_nf; rfl)
  exact (h0'.mean h2').mean (h1'.mean h3')

end SigmaModel.ObsEdgeMap
