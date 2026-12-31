module

public import SigmaModel.Statements.Cal.SamplingSteps
public import SigmaModel.Proofs.Prob.Path.Box
public import SigmaModel.Proofs.Prob.Path.Cone
public import SigmaModel.Proofs.Geom.SphereNet.Avoidance
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Face filling for CalPieceGeometry, P2:L4596–4602

Boundary spins on a rectangle with sides in `[K, 2K]` and adjacent chords at most `16/K`
have a sphere-valued filling with adjacent chords `O_n(1)/K`: extend linearly in the ambient
space, project to the sphere, and cone away from a pole.
-/

public section

open Metric
open scoped NNReal

namespace SigmaModel.CalPieceGeometry

open Cal ProbPath

noncomputable section

/-- The rescaled position of a grid point in the square `[-1,1]²`. -/
private def pos {a b : ℕ} (x : ProbRect a b) : Fin 2 → ℝ := ![coord x.1, coord x.2]

private theorem dist_pos_le {a b : ℕ} (x y : ProbRect a b) {r : ℝ} (hr : 0 ≤ r)
    (h1 : dist (coord x.1) (coord y.1) ≤ r) (h2 : dist (coord x.2) (coord y.2) ≤ r) :
    dist (pos x) (pos y) ≤ r := by
  refine (dist_pi_le_iff hr).2 fun i => ?_
  fin_cases i
  · exact h1
  · exact h2

private theorem coord_dist_le_pos {a b : ℕ} (x y : ProbRect a b) :
    dist (coord x.1) (coord y.1) ≤ dist (pos x) (pos y) ∧
      dist (coord x.2) (coord y.2) ≤ dist (pos x) (pos y) :=
  ⟨dist_le_pi_dist (pos x) (pos y) 0, dist_le_pi_dist (pos x) (pos y) 1⟩

private theorem norm_pos_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x : ProbRect a b) :
    ‖pos x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  fin_cases i
  · exact coord_bounds ha x.1
  · exact coord_bounds hb x.2

private theorem norm_pos_boundary {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x : ProbRect a b)
    (hx : probRectBoundary x) : ‖pos x‖ = 1 := by
  refine le_antisymm (norm_pos_le ha hb x) ?_
  have h (i : Fin 2) : |pos x i| ≤ ‖pos x‖ := norm_le_pi_norm (pos x) i
  rcases hx with hx | hx | hx | hx
  · simpa [pos, coord_zero _ hx] using h 0
  · simpa [pos, coord_last ha _ hx] using h 0
  · simpa [pos, coord_zero _ hx] using h 1
  · simpa [pos, coord_last hb _ hx] using h 1

private theorem abs_sub_eq_coord {a : ℕ} (ha : 0 < a) (i j : Fin (a+1)) :
    |(i.val : ℝ) - j.val| = a / 2 * dist (coord i) (coord j) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h : coord i - coord j = 2 / a * ((i.val : ℝ) - j.val) := by
    unfold coord
    ring
  rw [Real.dist_eq, h, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / a by positivity)]
  field_simp

private theorem pos_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (pos : ProbRect a b → Fin 2 → ℝ) := by
  intro x y h
  have key {m : ℕ} (hm : 0 < m) (i j : Fin (m+1)) (hij : coord i = coord j) : i = j := by
    have h := abs_sub_eq_coord hm i j
    rw [hij, dist_self, mul_zero, abs_eq_zero, sub_eq_zero] at h
    exact Fin.ext (by exact_mod_cast h)
  exact Prod.ext (key ha _ _ (congrFun h 0)) (key hb _ _ (congrFun h 1))

/-- Grid points of the perimeter are dense at the mesh scale in the perimeter of the square. -/
private theorem pos_cover {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : r < 1)
    (hmesh : max (2/(a : ℝ)) (2/(b : ℝ)) ≤ r) (u : sphere (0 : Fin 2 → ℝ) 1) :
    ∃ x : ProbRect a b, probRectBoundary x ∧ dist u.val (pos x) ≤ r := by
  have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
  have hv : (![u.val 0, u.val 1, 0] : Box) ∈ sphere (0 : Box) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · fin_cases i
      · exact (norm_le_pi_norm u.val 0).trans hu.le
      · exact (norm_le_pi_norm u.val 1).trans hu.le
      · simp
    · refine hu.symm.le.trans ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      fin_cases i
      · exact norm_le_pi_norm (![u.val 0, u.val 1, 0] : Box) 0
      · exact norm_le_pi_norm (![u.val 0, u.val 1, 0] : Box) 1
  obtain ⟨⟨⟨x, t⟩, ht, hx⟩, hz⟩ := sample_cover ha hb ⟨_, hv⟩
  have hz' := hz.trans hmesh
  have hr0 : 0 ≤ r := dist_nonneg.trans hz'
  have h2 := (dist_le_pi_dist _ _ (2 : Fin 3)).trans hz'
  change dist (0 : ℝ) (2 * t - 1) ≤ r at h2
  rw [Real.dist_eq, zero_sub, abs_neg] at h2
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  refine ⟨x, ?_, ?_⟩
  · rcases hx with h | h | h
    · change t = 0 at h
      rw [h] at h3
      linarith
    · change t = 1 at h
      rw [h] at h4
      linarith
    · exact h
  · refine (dist_pi_le_iff hr0).2 fun i => ?_
    fin_cases i
    · exact (dist_le_pi_dist _ _ (0 : Fin 3)).trans hz'
    · exact (dist_le_pi_dist _ _ (1 : Fin 3)).trans hz'

/-- A boundary map with the chord bound on the perimeter bonds is Lipschitz for the lattice
distance, across all sides. -/
private theorem lattice_dist {a b n K : ℕ} (hK : 0 < K) (hKa : K ≤ a) (hKb : K ≤ b)
    (v : ProbRect a b → Sph n)
    (hv : ∀ x y, probRectEdge x y → probRectBoundary x → probRectBoundary y →
      dist (v x) (v y) ≤ 16 / (K : ℝ))
    (x y : ProbRect a b) (hx : probRectBoundary x) (hy : probRectBoundary y) :
    dist (v x) (v y) ≤
      16 / (K : ℝ) * (|(x.1.val : ℝ) - y.1.val| + |(x.2.val : ℝ) - y.2.val|) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h16 : (0 : ℝ) ≤ 16 / K := by positivity
  have vert (i : Fin (a+1)) (hi : i.val = 0 ∨ i.val = a) (j j' : Fin (b+1)) :
      dist (v (i, j)) (v (i, j')) ≤ 16 / (K : ℝ) * |(j.val : ℝ) - j'.val| := by
    have hbd (j : Fin (b+1)) : probRectBoundary (i, j) := by
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
    exact fin_dist_le_of_succ (fun j => v (i, j))
      (fun j j' h => hv _ _ (Or.inr ⟨h, rfl⟩) (hbd j) (hbd j')) j j'
  have horiz (j : Fin (b+1)) (hj : j.val = 0 ∨ j.val = b) (i i' : Fin (a+1)) :
      dist (v (i, j)) (v (i', j)) ≤ 16 / (K : ℝ) * |(i.val : ℝ) - i'.val| := by
    have hbd (i : Fin (a+1)) : probRectBoundary (i, j) := Or.inr (Or.inr hj)
    exact fin_dist_le_of_succ (fun i => v (i, j))
      (fun i i' h => hv _ _ (Or.inl ⟨h, rfl⟩) (hbd i) (hbd i')) i i'
  have far {m : ℕ} (hm : K ≤ m) (i j : Fin (m+1)) (hi : i.val = 0 ∨ i.val = m)
      (hj : j.val = 0 ∨ j.val = m) (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s) :
      dist (v x) (v y) ≤ 16 / (K : ℝ) * (|(i.val : ℝ) - j.val| + s) := by
    have hm' : (K : ℝ) ≤ m := by exact_mod_cast hm
    have h : |(i.val : ℝ) - j.val| = m := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · omega
      · rw [hi, hj]
        simp
      · rw [hi, hj]
        simp
      · omega
    have h2 : dist (v x) (v y) ≤ 2 := by
      change dist (v x : Amb n) (v y : Amb n) ≤ 2
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
      norm_num
    have h16' : (16 : ℝ) ≤ 16 / K * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK']
      linarith
    rw [h, mul_add]
    linarith [mul_nonneg h16 hs]
  have hx' : (x.1.val = 0 ∨ x.1.val = a) ∨ (x.2.val = 0 ∨ x.2.val = b) := by
    simpa only [probRectBoundary, or_assoc] using hx
  have hy' : (y.1.val = 0 ∨ y.1.val = a) ∨ (y.2.val = 0 ∨ y.2.val = b) := by
    simpa only [probRectBoundary, or_assoc] using hy
  rcases hx' with hx1 | hx2 <;> rcases hy' with hy1 | hy2
  · by_cases h : x.1 = y.1
    · have h' := vert x.1 hx1 x.2 y.2
      rw [show (x.1, y.2) = y from Prod.ext h rfl] at h'
      refine h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) h16)
    · exact far hKa x.1 y.1 hx1 hy1 h (abs_nonneg _)
  · have h1 := vert x.1 hx1 x.2 y.2
    have h2 := horiz y.2 hy2 x.1 y.1
    have h := (dist_triangle (v x) (v (x.1, y.2)) (v y)).trans (add_le_add h1 h2)
    linarith
  · have h1 := horiz x.2 hx2 x.1 y.1
    have h2 := vert y.1 hy1 x.2 y.2
    have h := (dist_triangle (v x) (v (y.1, x.2)) (v y)).trans (add_le_add h1 h2)
    linarith
  · by_cases h : x.2 = y.2
    · have h' := horiz x.2 hx2 x.1 y.1
      rw [show (y.1, x.2) = y from Prod.ext rfl h] at h'
      refine h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) h16)
    · rw [add_comm]
      exact far hKb x.2 y.2 hx2 hy2 h (abs_nonneg _)

/-- An ambient Lipschitz extension of the boundary spins, with a constant free of `K`. -/
private theorem boundary_extension {a b n K : ℕ} (hK : 0 < K) (hKa : K ≤ a)
    (ha2 : a ≤ 2 * K) (hKb : K ≤ b) (hb2 : b ≤ 2 * K) (v : ProbRect a b → Sph n)
    (hv : ∀ x y, probRectEdge x y → probRectBoundary x → probRectBoundary y →
      dist (v x) (v y) ≤ 16 / (K : ℝ)) :
    ∃ G : (Fin 2 → ℝ) → Amb n,
      LipschitzWith (lipschitzExtensionConstant (Amb n) * 32) G ∧
      ∀ x, probRectBoundary x → G (pos x) = v x := by
  have ha : 0 < a := hK.trans_le hKa
  have hb : 0 < b := hK.trans_le hKb
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let p := fun x : {x : ProbRect a b // probRectBoundary x} => pos x.val
  have hinj : Function.Injective p := (pos_injective ha hb).comp Subtype.val_injective
  let f := Function.extend p (fun x => (v x.val : Amb n)) (fun _ => 0)
  have hf (x) : f (p x) = v x.val := hinj.extend_apply _ _ _
  have hL : LipschitzOnWith 32 f (Set.range p) := by
    refine lipschitzOnWith_iff_dist_le_mul.2 ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hf, hf]
    change dist (v x.val) (v y.val) ≤ 32 * dist (pos x.val) (pos y.val)
    have side {m : ℕ} (hm : 0 < m) (hm2 : m ≤ 2 * K) (i j : Fin (m+1))
        (h : dist (coord i) (coord j) ≤ dist (pos x.val) (pos y.val)) :
        |(i.val : ℝ) - j.val| ≤ K * dist (pos x.val) (pos y.val) := by
      rw [abs_sub_eq_coord hm]
      have : (m : ℝ) ≤ 2 * K := by exact_mod_cast hm2
      exact mul_le_mul (by linarith) h dist_nonneg hK'.le
    have h1 := side ha ha2 _ _ (coord_dist_le_pos x.val y.val).1
    have h2 := side hb hb2 _ _ (coord_dist_le_pos x.val y.val).2
    refine (lattice_dist hK hKa hKb v hv _ _ x.property y.property).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq ?_
    field_simp
    ring
  obtain ⟨G, hG, he⟩ := hL.extend_finite_dimension
  refine ⟨G, hG, fun x hx => ?_⟩
  rw [← he (Set.mem_range_self (⟨x, hx⟩ : {x : ProbRect a b // probRectBoundary x}))]
  exact hf ⟨x, hx⟩

/-- Faces with sides in `[K, 2K]` can be filled with chords `B/K`, with `B` depending on `n`
alone. -/
theorem exists_face_filling (n : ℕ) (hn : 3 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∃ K₀ : ℕ, 3 ≤ K₀ ∧
    ∀ K a b : ℕ, K₀ ≤ K → K ≤ a → a ≤ 2 * K → K ≤ b → b ≤ 2 * K →
    ∀ v : ProbRect a b → Sph n,
      (∀ x y, probRectEdge x y → probRectBoundary x → probRectBoundary y →
        dist (v x) (v y) ≤ 16 / (K : ℝ)) →
      ∃ q : ProbRect a b → Sph n, (∀ x, probRectBoundary x → q x = v x) ∧
        ∀ x y, probRectEdge x y → dist (q x) (q y) ≤ B / K := by
  set C : ℝ≥0 := lipschitzExtensionConstant (Amb n) * 32 with hC
  obtain ⟨ε, hε, -, havoid⟩ := CubeBoundaryAvoidance.proof 2 n le_rfl (by norm_num)
    (by omega) (4 * C)
  set D : ℝ := (8/ε) * (2 + 2 * ((4 * C : ℝ≥0) : ℝ)) with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (C : ℝ))
  refine ⟨2 * D, by positivity, max 3 N, le_max_left _ _, ?_⟩
  intro K a b hK hKa ha2 hKb hb2 v hv
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have ha : 0 < a := hK0.trans_le hKa
  have hb : 0 < b := hK0.trans_le hKb
  have hmesh : max (2/(a : ℝ)) (2/(b : ℝ)) ≤ 2/(K : ℝ) :=
    max_le (div_le_div_of_nonneg_left (by norm_num) hK' (by exact_mod_cast hKa))
      (div_le_div_of_nonneg_left (by norm_num) hK' (by exact_mod_cast hKb))
  have hmesh1 : 2/(K : ℝ) < 1 := by
    rw [div_lt_one hK']
    exact_mod_cast (show 2 < K by omega)
  obtain ⟨G, hG, hGv⟩ := boundary_extension hK0 hKa ha2 hKb hb2 v hv
  rw [← hC] at hG
  have hCK : 4 * (C : ℝ) ≤ K :=
    hN.le.trans (by exact_mod_cast (le_max_right 3 N).trans hK)
  have hlow (u : sphere (0 : Fin 2 → ℝ) 1) : (1/2 : ℝ) ≤ ‖G u‖ := by
    obtain ⟨x, hx, hux⟩ := pos_cover ha hb hmesh1 hmesh u
    have h : dist (G u) (v x : Amb n) ≤ 1/2 := by
      rw [← hGv x hx]
      refine (hG.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left hux C.coe_nonneg).trans ?_)
      rw [← mul_div_assoc, div_le_iff₀ hK']
      linarith
    rw [dist_eq_norm, norm_sub_rev] at h
    have h' := norm_sub_norm_le (v x : Amb n) (G u)
    rw [norm_eq_of_mem_sphere] at h'
    linarith
  let p₀ : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let f := fun u : sphere (0 : Fin 2 → ℝ) 1 => unitize p₀ (G u)
  have hf : LipschitzWith (4 * C) f := by
    refine lipschitzWith_iff_dist_le_mul.2 fun u w => ?_
    refine (unitize_dist p₀ (by norm_num : (0 : ℝ) < 1/2) (hlow u) (hlow w)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hG.dist_le_mul u.val w.val) (by norm_num)).trans_eq ?_
    rw [Subtype.dist_eq]
    push_cast
    ring
  obtain ⟨pole, hpole⟩ := havoid f hf
  obtain ⟨x₀, hx₀, -⟩ := pos_cover (a := a) (b := b) ha hb hmesh1 hmesh
    ⟨pos ((0, 0) : ProbRect a b),
      mem_sphere_zero_iff_norm.2 (norm_pos_boundary ha hb _ (Or.inl rfl))⟩
  let u₀ : sphere (0 : Fin 2 → ℝ) 1 :=
    ⟨pos x₀, mem_sphere_zero_iff_norm.2 (norm_pos_boundary ha hb _ hx₀)⟩
  obtain ⟨g, hg, hgf⟩ := cone_extension u₀ pole hf hε (fun w => (hpole w).le)
  refine ⟨fun x => g (pos x), fun x hx => ?_, fun x y hxy => ?_⟩
  · have h := hgf ⟨pos x, mem_sphere_zero_iff_norm.2 (norm_pos_boundary ha hb x hx)⟩
    refine h.trans ?_
    change unitize p₀ (G (pos x)) = v x
    rw [hGv x hx, unitize_unit]
  · have hmem (z : ProbRect a b) : pos z ∈ closedBall (0 : Fin 2 → ℝ) 1 :=
      mem_closedBall_zero_iff.2 (norm_pos_le ha hb z)
    have hxy' : dist (pos x) (pos y) ≤ 2/(K : ℝ) := by
      have h := (point_dist_le ha hb hxy (rfl : (0 : ℝ) = 0)).trans hmesh
      exact dist_pos_le x y (by positivity) ((dist_le_pi_dist _ _ (0 : Fin 3)).trans h)
        ((dist_le_pi_dist _ _ (1 : Fin 3)).trans h)
    refine (hg.dist_le_mul _ (hmem x) _ (hmem y)).trans ?_
    refine (mul_le_mul_of_nonneg_left hxy' (NNReal.coe_nonneg _)).trans_eq ?_
    change D * (2/(K : ℝ)) = 2 * D / K
    ring

end

end SigmaModel.CalPieceGeometry
