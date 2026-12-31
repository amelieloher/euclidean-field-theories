module

public import SigmaModel.Proofs.Prob.Path.Boundary
public import SigmaModel.Proofs.Prob.Path.Cone
public import SigmaModel.Proofs.Geom.SphereNet.Avoidance

/-! Uniform geometric filling of the prescribed box boundary, P2:L4596–4602, L6209. -/

public section

open scoped NNReal

namespace SigmaModel.ProbPath

noncomputable section

/-- A reference path with its endpoint, perimeter, time and chord bounds. -/
structure ReferencePath {K a b n : ℕ} (L : ℝ≥0)
    (q q' : Config (ProbRect a b) n) where
  path : ℝ → Config (ProbRect a b) n
  start : path 0 = q
  finish : path 1 = q'
  time : ∀ x, LipschitzOnWith L (fun t => path t x) (Set.Icc 0 1)
  perimeter : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, probRectBoundary x → path t x = q x
  edge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y, probRectEdge x y →
    dist (path t x) (path t y) ≤ (L : ℝ)/K

private theorem boundary_norm {K a b n : ℕ} (h : Scale K a b) {L : ℝ≥0}
    (hK : 4*(L : ℝ) ≤ K) {G : Box → Amb n} (hG : LipschitzWith L G)
    {q q' : Config (ProbRect a b) n}
    (he : ∀ z : BoundarySample a b, G (point z.val.1 z.val.2) = (sampleValue q q' z.val : Amb n))
    (u : Metric.sphere (0 : Box) 1) : (1/2 : ℝ) ≤ ‖G u‖ := by
  obtain ⟨z, hz⟩ := sample_cover h.apos h.bpos u
  have hk : (0 : ℝ) < K := by exact_mod_cast h.pos
  have hc : dist (G u) (G (point z.val.1 z.val.2)) ≤ (1/2 : ℝ) := by
    calc
      _ ≤ (L : ℝ)*dist u.val (point z.val.1 z.val.2) := hG.dist_le_mul _ _
      _ ≤ (L : ℝ)*(2/(K : ℝ)) :=
        mul_le_mul_of_nonneg_left (hz.trans h.mesh) L.coe_nonneg
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hk).2
        linarith
  rw [he z, dist_eq_norm] at hc
  have hn := norm_eq_of_mem_sphere (sampleValue q q' z.val)
  have ht := norm_sub_le (G u) (G u - (sampleValue q q' z.val : Amb n))
  rw [sub_sub_cancel] at ht
  linarith

private theorem sphere_boundary {K a b n : ℕ} (h : Scale K a b) {L : ℝ≥0}
    (hK : 4*(L : ℝ) ≤ K) {G : Box → Amb n} (hG : LipschitzWith L G)
    {q q' : Config (ProbRect a b) n}
    (he : ∀ z : BoundarySample a b, G (point z.val.1 z.val.2) = (sampleValue q q' z.val : Amb n))
    (p : Sph n) :
    ∃ f : Metric.sphere (0 : Box) 1 → Sph n, LipschitzWith (4*L) f ∧
      ∀ z : BoundarySample a b, f ⟨point z.val.1 z.val.2, point_mem_sphere h.apos h.bpos z⟩ =
        sampleValue q q' z.val := by
  let f := fun u : Metric.sphere (0 : Box) 1 => unitize p (G u)
  have H := boundary_norm h hK hG he
  refine ⟨f, lipschitzWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro u v
    calc
      _ ≤ (2/(1/2 : ℝ))*dist (G u) (G v) :=
        unitize_dist p (by norm_num) (H u) (H v)
      _ ≤ (2/(1/2 : ℝ))*((L : ℝ)*dist u v) :=
        mul_le_mul_of_nonneg_left (hG.dist_le_mul u.val v.val) (by norm_num)
      _ = _ := by push_cast; ring
  · intro z
    change unitize p (G (point z.val.1 z.val.2)) = _
    rw [he z, unitize_unit]

private theorem reference_of_filling {K a b n : ℕ} (h : Scale K a b) {D : ℝ}
    {q q' : Config (ProbRect a b) n} (hq : Admissible D K (q,q')) {L : ℝ≥0}
    (g : Box → Sph n) (hg : LipschitzOnWith L g (Metric.closedBall 0 1))
    (he : ∀ z : BoundarySample a b, g (point z.val.1 z.val.2) = sampleValue q q' z.val) :
    Nonempty (ReferencePath (K := K) (2*L) q q') := by
  have hmem (x : ProbRect a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      point x t ∈ Metric.closedBall (0 : Box) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact point_norm_le h.apos h.bpos x ht
  let P (t : ℝ) (x : ProbRect a b) := g (point x t)
  have hstart (x : ProbRect a b) : P 0 x = q x := by
    let z : BoundarySample a b := ⟨(x,0), by constructor <;> norm_num, Or.inl rfl⟩
    have hh := he z
    change P 0 x = sampleValue q q' (x,0) at hh
    simpa [sampleValue] using hh
  have hfinish (x : ProbRect a b) : P 1 x = q' x := by
    let z : BoundarySample a b := ⟨(x,1), by constructor <;> norm_num, Or.inr (Or.inl rfl)⟩
    have hh := he z
    change P 1 x = sampleValue q q' (x,1) at hh
    simpa [sampleValue] using hh
  refine ⟨⟨P, funext hstart, funext hfinish, ?_, ?_, ?_⟩⟩
  · intro x
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht s hs
    calc
      _ ≤ (L : ℝ)*dist (point x t) (point x s) :=
        hg.dist_le_mul _ (hmem x ht) _ (hmem x hs)
      _ ≤ (L : ℝ)*(2*dist t s) :=
        mul_le_mul_of_nonneg_left (point_time_dist x t s) L.coe_nonneg
      _ = _ := by push_cast; ring
  · intro t ht x hx
    let z : BoundarySample a b := ⟨(x,t), ht, Or.inr (Or.inr hx)⟩
    have hh := he z
    change P t x = sampleValue q q' (x,t) at hh
    rw [hh]
    simp only [sampleValue]
    split_ifs
    · exact (hq.2 x hx).symm
    · rfl
  · intro t ht x y hx
    calc
      _ ≤ (L : ℝ)*dist (point x t) (point y t) :=
        hg.dist_le_mul _ (hmem x ht) _ (hmem y ht)
      _ ≤ (L : ℝ)*(2/(K : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((point_dist_le h.apos h.bpos hx rfl).trans h.mesh) L.coe_nonneg
      _ = _ := by push_cast; ring

/-- Uniform reference paths exist for all sufficiently fine rectangles. -/
theorem reference_paths (n : ℕ) (hn : 3 < n) (D : ℝ) (hD : 0 ≤ D) :
    ∃ (L : ℝ≥0) (K₀ : ℕ), 0 < L ∧ 4 ≤ K₀ ∧
      ∀ {K a b : ℕ}, K₀ ≤ K → Scale K a b →
      ∀ {q q' : Config (ProbRect a b) n}, Admissible D K (q,q') →
        Nonempty (ReferencePath (K := K) L q q') := by
  let A : ℝ≥0 := lipschitzExtensionConstant (Amb n) * Real.toNNReal (4*D+1)
  obtain ⟨ε, hε, _, hp⟩ := CubeBoundaryAvoidance.proof 3 n (by norm_num) (by norm_num)
    hn (4*A)
  let B : ℝ≥0 := ⟨(8/ε)*(2+2*((4*A : ℝ≥0) : ℝ)), by positivity⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4*(A : ℝ))
  refine ⟨2*B, max 4 N, ?_, le_max_left _ _, ?_⟩
  · apply mul_pos (by norm_num)
    change (0 : ℝ) < (8/ε)*(2+2*((4*A : ℝ≥0) : ℝ))
    positivity
  intro K a b hK h q q' hq
  have hAK : 4*(A : ℝ) ≤ K := hN.le.trans (by exact_mod_cast (le_max_right 4 N).trans hK)
  obtain ⟨G,hG,he⟩ := ambient_extension h hD hq
  obtain ⟨f,hf,hfe⟩ := sphere_boundary h hAK hG he (q (0,0))
  obtain ⟨p,hp⟩ := hp f hf
  let z : BoundarySample a b := ⟨((0,0),0), by constructor <;> norm_num, Or.inl rfl⟩
  let u : Metric.sphere (0 : Box) 1 :=
    ⟨point z.val.1 z.val.2, point_mem_sphere h.apos h.bpos z⟩
  obtain ⟨g,hg,hge⟩ := cone_extension u p hf hε (fun v => (hp v).le)
  apply reference_of_filling h hq g hg
  intro w
  exact (hge ⟨point w.val.1 w.val.2, point_mem_sphere h.apos h.bpos w⟩).trans (hfe w)

end

end SigmaModel.ProbPath
