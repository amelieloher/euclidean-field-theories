module

public import SigmaModel.Proofs.Prob.Path.Box
public import SigmaModel.Proofs.Prob.Path.Normalize
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Lipschitz boundary extension, P2:L4596 and P2:L6209. -/

public section

open scoped NNReal

namespace SigmaModel.ProbPath

noncomputable section

structure Scale (K a b : ℕ) : Prop where
  pos : 0 < K
  ka : K ≤ a
  a4 : a ≤ 4*K
  kb : K ≤ b
  b4 : b ≤ 4*K

theorem Scale.apos {K a b : ℕ} (h : Scale K a b) : 0 < a := h.pos.trans_le h.ka
theorem Scale.bpos {K a b : ℕ} (h : Scale K a b) : 0 < b := h.pos.trans_le h.kb

theorem Scale.mesh {K a b : ℕ} (h : Scale K a b) :
    max (2/(a : ℝ)) (2/(b : ℝ)) ≤ 2/(K : ℝ) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast h.pos
  exact max_le (div_le_div_of_nonneg_left (by norm_num) hk (by exact_mod_cast h.ka))
    (div_le_div_of_nonneg_left (by norm_num) hk (by exact_mod_cast h.kb))

@[expose] def Admissible {a b n : ℕ} (D : ℝ) (K : ℕ)
    (z : Config (ProbRect a b) n × Config (ProbRect a b) n) : Prop :=
  (∀ x y, probRectEdge x y → dist (z.1 x) (z.1 y) ≤ D/K ∧
    dist (z.2 x) (z.2 y) ≤ D/K) ∧
  (∀ x, probRectBoundary x → z.1 x = z.2 x)

private theorem coord_dist_mul {a : ℕ} (ha : 0 < a) (i j : Fin (a+1)) :
    (a : ℝ)*dist (coord i) (coord j) = 2*|(i.val : ℝ)-j.val| := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Real.dist_eq, coord, coord]
  have he : 2*(i.val : ℝ)/a-1-(2*(j.val : ℝ)/a-1) =
      2*((i.val : ℝ)-j.val)/a := by ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos ha']
  field_simp

private theorem coord_bound {K a : ℕ} (hK : 0 < K) (ha : 0 < a) (ha4 : a ≤ 4*K)
    {D : ℝ} (hD : 0 ≤ D) (i j : Fin (a+1)) {d : ℝ} (hd : dist (coord i) (coord j) ≤ d) :
    D/K * |(i.val : ℝ)-j.val| ≤ 2*D*d := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have h4 : (a : ℝ) ≤ 4*(K : ℝ) := by exact_mod_cast ha4
  have h0 : 0 ≤ d := (dist_nonneg).trans hd
  have he := coord_dist_mul ha i j
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ (a : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h4 h0
  have h₃ : |(i.val : ℝ)-j.val| ≤ 2*(K : ℝ)*d := by linarith
  calc
    _ ≤ D/K * (2*(K : ℝ)*d) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by field_simp

private theorem spatial_bound {K a b n : ℕ} (h : Scale K a b) {D : ℝ} (hD : 0 ≤ D)
    (q : Config (ProbRect a b) n) (hq : ∀ x y, probRectEdge x y → dist (q x) (q y) ≤ D/K)
    (x y : ProbRect a b) (t s : ℝ) :
    dist (q x) (q y) ≤ 4*D*dist (point x t) (point y s) := by
  let z : ProbRect a b := (y.1,x.2)
  have hx := fin_dist_le_of_succ (fun i => q (i,x.2))
    (fun i j h => hq _ _ (Or.inl ⟨h,rfl⟩)) x.1 y.1
  have hy := fin_dist_le_of_succ (fun j => q (y.1,j))
    (fun i j h => hq _ _ (Or.inr ⟨h,rfl⟩)) x.2 y.2
  have h₁ := coord_bound h.pos h.apos h.a4 hD x.1 y.1
    (dist_le_pi_dist (point x t) (point y s) 0)
  have h₂ := coord_bound h.pos h.bpos h.b4 hD x.2 y.2
    (dist_le_pi_dist (point x t) (point y s) 1)
  change dist (q x) (q z) ≤ _ at hx
  change dist (q z) (q y) ≤ _ at hy
  linarith [dist_triangle (q x) (q z) (q y)]

@[expose] def sampleValue {a b n : ℕ} (q q' : Config (ProbRect a b) n)
    (z : ProbRect a b × ℝ) : Sph n := if z.2 = 1 then q' z.1 else q z.1

private theorem sample_dist {K a b n : ℕ} (h : Scale K a b) {D : ℝ} (hD : 0 ≤ D)
    {q q' : Config (ProbRect a b) n} (hq : Admissible D K (q,q'))
    (z w : BoundarySample a b) :
    dist (sampleValue q q' z.val) (sampleValue q q' w.val) ≤
      (4*D+1)*dist (point z.val.1 z.val.2) (point w.val.1 w.val.2) := by
  have H (v : Config (ProbRect a b) n)
      (hv : ∀ x y, probRectEdge x y → dist (v x) (v y) ≤ D/K) :
      dist (v z.val.1) (v w.val.1) ≤
        (4*D+1)*dist (point z.val.1 z.val.2) (point w.val.1 w.val.2) :=
    (spatial_bound h hD v hv _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith : 4*D ≤ 4*D+1) dist_nonneg)
  have Hq := H q (fun x y he => (hq.1 x y he).1)
  have Hq' := H q' (fun x y he => (hq.1 x y he).2)
  have Hcross (ht : z.val.2 = 1 ∧ w.val.2 = 0 ∨ z.val.2 = 0 ∧ w.val.2 = 1)
      (v v' : Sph n) : dist v v' ≤
      (4*D+1)*dist (point z.val.1 z.val.2) (point w.val.1 w.val.2) := by
    have h₂ := dist_le_pi_dist (point z.val.1 z.val.2) (point w.val.1 w.val.2) 2
    change dist (2*z.val.2-1) (2*w.val.2-1) ≤ _ at h₂
    rcases ht with ⟨hz, hw⟩ | ⟨hz, hw⟩ <;> rw [hz, hw, Real.dist_eq] at h₂ <;>
      norm_num at h₂
    all_goals
      have hv : dist v v' ≤ 2 := by
        change dist (v : Amb n) (v' : Amb n) ≤ _
        rw [dist_eq_norm]
        linarith [norm_sub_le (v : Amb n) (v' : Amb n), norm_eq_of_mem_sphere v,
          norm_eq_of_mem_sphere v']
      rw [hz, hw]
      exact hv.trans (h₂.trans (le_mul_of_one_le_left dist_nonneg (by linarith)))
  unfold sampleValue
  split_ifs with hz hw hw
  · exact Hq'
  · rcases w.property.2 with h₀ | h₁ | hb
    · exact Hcross (Or.inl ⟨hz,h₀⟩) _ _
    · exact (hw h₁).elim
    · rw [show q w.val.1 = q' w.val.1 from hq.2 _ hb]
      exact Hq'
  · rcases z.property.2 with h₀ | h₁ | hb
    · exact Hcross (Or.inr ⟨h₀,hw⟩) _ _
    · exact (hz h₁).elim
    · rw [show q z.val.1 = q' z.val.1 from hq.2 _ hb]
      exact Hq'
  · exact Hq

/-- A Lipschitz ambient extension of the prescribed boundary samples. -/
theorem ambient_extension {K a b n : ℕ} (h : Scale K a b) {D : ℝ} (hD : 0 ≤ D)
    {q q' : Config (ProbRect a b) n} (hq : Admissible D K (q,q')) :
    ∃ G : Box → Amb n,
      LipschitzWith (lipschitzExtensionConstant (Amb n) *
        Real.toNNReal (4*D+1)) G ∧
      ∀ z : BoundarySample a b, G (point z.val.1 z.val.2) = (sampleValue q q' z.val : Amb n) := by
  let pos := fun z : BoundarySample a b => point z.val.1 z.val.2
  let f := fun z : BoundarySample a b => (sampleValue q q' z.val : Amb n)
  have hinj : Function.Injective pos :=
    (point_injective h.apos h.bpos).comp Subtype.val_injective
  let v := Function.extend pos f (fun _ => 0)
  have hv (z : BoundarySample a b) : v (pos z) = f z := hinj.extend_apply _ _ _
  have hL : LipschitzOnWith (Real.toNNReal (4*D+1)) v (Set.range pos) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    rw [hv, hv]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact sample_dist h hD hq z w
  obtain ⟨G, hG, he⟩ := hL.extend_finite_dimension
  refine ⟨G, hG, fun z => ?_⟩
  have he' := he (Set.mem_range_self z)
  change v (pos z) = G (pos z) at he'
  rw [hv] at he'
  exact he'.symm

end

end SigmaModel.ProbPath
