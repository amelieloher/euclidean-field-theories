module

public import SigmaModel.Proofs.Grad.PathEstimates.Path
import SigmaModel.Proofs.Cluster.Routing.RelativeArc

/-!
# The local path estimate
For `GradPathEstimates.Stmt` (P2:L3333–3346): a tangent velocity along shortest paths in a
chart, its projection at the starting spin, and the squared difference of two velocities.
-/

public section

namespace SigmaModel.GradPathEstimates

open Bg Grad

variable {R n : ℕ} [NeZero R] {τ : ℝ} {V : Config (Site R R) n} {w : Site R R → Amb n}

/-- The projected increments at one site (`d_Y` of L3325). -/
@[expose] noncomputable def dvar (V : Config (Site R R) n) (w : Site R R → Amb n)
    (y : Site R R) : ℝ :=
  Real.sqrt (projectedEdge V w y)

/-- The convolution of the projected increments (`B_x` of L3326). -/
@[expose] noncomputable def bvar (α : ℝ) (V : Config (Site R R) n) (w : Site R R → Amb n)
    (x : Site R R) : ℝ :=
  ∑ y, Real.exp (-α * siteDist x y) * dvar V w y

theorem dvar_nonneg (y : Site R R) : 0 ≤ dvar V w y := Real.sqrt_nonneg _

theorem bvar_nonneg (α : ℝ) (x : Site R R) : 0 ≤ bvar α V w x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (dvar_nonneg _)

theorem projectedEdge_nonneg (y : Site R R) : 0 ≤ projectedEdge V w y :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem edgeVar_nonneg (y : Site R R) : 0 ≤ edgeVariation (Bg.ambientConfig V) y :=
  Real.sqrt_nonneg _

omit [NeZero R] in
/-- Neighbouring spins of a chart are closer than its size. -/
theorem norm_sub_lt_of_dist_one (hV : V ∈ Compact.chart τ) {x y : Site R R}
    (h : siteDist x y = 1) : ‖(V x : Amb n) - V y‖ < τ := by
  rcases ScreenRouting.unit_bond h with ⟨i, hi⟩ | ⟨i, hi⟩
  · have := hV (x, i)
    rwa [Compact.chord, Bond.tip, ← hi] at this
  · have := hV (y, i)
    rw [Compact.chord, Bond.tip, ← hi] at this
    rwa [norm_sub_rev]

theorem norm_sub_le_edgeVar {x y : Site R R} (h : siteDist x y = 1) :
    ‖(V x : Amb n) - V y‖ ≤ edgeVariation (Bg.ambientConfig V) x := by
  rw [norm_sub_rev]
  refine Real.le_sqrt_of_sq_le ?_
  refine le_of_eq_of_le (ite_eq_left h).symm (Finset.single_le_sum
    (f := fun z => if siteDist x z = 1 then
      ‖Bg.ambientConfig V z - Bg.ambientConfig V x‖ ^ 2 else 0)
    (fun z _ => by positivity) (Finset.mem_univ y))

theorem norm_proj_le_dvar {x y : Site R R} (h : siteDist x y = 1) :
    ‖spinProj (V x : Amb n) (w y - w x)‖ ≤ dvar V w x := by
  refine Real.le_sqrt_of_sq_le ?_
  refine le_of_eq_of_le (ite_eq_left h).symm (Finset.single_le_sum
    (f := fun z => if siteDist x z = 1 then ‖spinProj (V x : Amb n) (w z - w x)‖ ^ 2 else 0)
    (fun z _ => by positivity) (Finset.mem_univ y))

/-- A shortest path carries the data of `PathData`. -/
theorem exists_pathData (hw : Tangent V w) (hV : V ∈ Compact.chart τ)
    (h1 : ∀ x y, siteDist x y = 1 → ‖(V x : Amb n) - V y‖ ≤ 1) (x y : Site R R) :
    ∃ v : ℕ → Site R R, v 0 = x ∧ v (siteDist x y) = y ∧
      (∀ k ≤ siteDist x y, siteDist x (v k) = k) ∧
      PathData (siteDist x y) τ (fun k => (V (v k) : Amb n)) (fun k => w (v k))
        (fun k => dvar V w (v k)) (fun k => edgeVariation (Bg.ambientConfig V) (v k)) := by
  obtain ⟨v, h0, hr, hd, hs⟩ := exists_path x y
  refine ⟨v, h0, hr, hd, ?_⟩
  exact
    { unit := fun k _ => norm_eq_of_mem_sphere (V (v k))
      tangent := fun k _ => hw (v k)
      proj := fun k hk => norm_proj_le_dvar (hs k hk)
      chord := fun k hk => norm_sub_le_edgeVar (hs k hk)
      chord_tau := fun k hk => (norm_sub_lt_of_dist_one hV (hs k hk)).le
      chord_one := fun k hk => h1 _ _ (hs k hk) }

/-- The growth of the velocity along a shortest path (L3333), with any rate of summation. -/
theorem norm_velocity_le (hτ : 0 ≤ τ) (hw : Tangent V w) (hV : V ∈ Compact.chart τ)
    (h1 : ∀ x y, siteDist x y = 1 → ‖(V x : Amb n) - V y‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (x y : Site R R) :
    ‖w y‖ ≤ Real.exp ((τ + β) * siteDist x y) * (‖w x‖ + bvar β V w x) := by
  obtain ⟨v, h0, hr, hd, P⟩ := exists_pathData hw hV h1 x y
  have h := P.le_top hτ (le_refl (siteDist x y))
  simp only [h0, hr] at h
  have hsum : ∑ k ∈ Finset.range (siteDist x y), dvar V w (v k) ≤
      Real.exp (β * siteDist x y) * bvar β V w x :=
    sum_path_le hβ x v _ hd _ dvar_nonneg
  have hE : 1 ≤ Real.exp (β * siteDist x y) := Real.one_le_exp (by positivity)
  refine h.trans ?_
  rw [add_mul, Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hE) hsum

/-- The three estimates of L3335–3342 at one site. -/
theorem local_bounds (hτ : 0 ≤ τ) (hw : Tangent V w) (hV : V ∈ Compact.chart τ)
    (h1 : ∀ x y, siteDist x y = 1 → ‖(V x : Amb n) - V y‖ ≤ 1) {α l : ℝ} (hα : 0 ≤ α)
    (x y : Site R R) (hT : edgeAverage α (Bg.ambientConfig V) x ≤ l) (hl : l ≤ 1) :
    let G := Real.exp ((3 * α + τ) * siteDist x y)
    let B := bvar α V w x
    ‖spinProj (V x : Amb n) (w y - w x)‖ ≤ 2 * G * (B + l ^ 2 * ‖w x‖) ∧
      |inner ℝ (V x : Amb n) (w y) + inner ℝ (w x) (V y : Amb n)| ≤
        2 * G * l * (B + l * ‖w x‖) ∧
      ‖(V y : Amb n) - V x‖ ≤ G * l := by
  intro G B
  obtain ⟨v, h0, hr, hd, P⟩ := exists_pathData hw hV h1 x y
  set r := siteDist x y with hrdef
  set E := Real.exp (α * r) with hEdef
  set F := Real.exp (τ * r) with hFdef
  set U := ‖w x‖ with hUdef
  have hG : G = E ^ 3 * F := by
    rw [hEdef, hFdef, ← Real.exp_nat_mul, ← Real.exp_add]
    change Real.exp _ = _
    rw [← hrdef]
    push_cast
    ring_nf
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hF : 1 ≤ F := Real.one_le_exp (by positivity)
  have hB : 0 ≤ B := bvar_nonneg _ _
  have hU : 0 ≤ U := norm_nonneg _
  have hd0 : ∑ k ∈ Finset.range r, dvar V w (v k) ≤ E * B :=
    sum_path_le hα x v _ hd _ dvar_nonneg
  have hc0 : ∑ k ∈ Finset.range r, edgeVariation (Bg.ambientConfig V) (v k) ≤ E * l :=
    (sum_path_le hα x v _ hd _ edgeVar_nonneg).trans
      (mul_le_mul_of_nonneg_left hT (Real.exp_nonneg _))
  have hc00 : 0 ≤ ∑ k ∈ Finset.range r, edgeVariation (Bg.ambientConfig V) (v k) :=
    Finset.sum_nonneg fun _ _ => edgeVar_nonneg _
  have hl0 : 0 ≤ l := le_trans (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_nonneg _) (edgeVar_nonneg _)) hT
  set M := F * (U + E * B) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ k ≤ r, ‖w (v k)‖ ≤ M := by
    intro k hk
    refine (P.le_top hτ hk).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    simp only [h0]
    exact add_le_add le_rfl hd0
  have hspin : ∀ k ≤ r, ‖(V (v k) : Amb n) - V x‖ ≤ E * l := by
    intro k hk
    have h := P.spin_sub_le hk
    simp only [h0] at h
    exact h.trans hc0
  have hy : ‖(V y : Amb n) - V x‖ ≤ E * l := by
    simpa only [hr] using hspin r le_rfl
  have hE2 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
  have hE1 : E ≤ E ^ 2 := le_self_pow₀ hE (by norm_num)
  have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ hl0 hl
  have hproj : ‖spinProj (V x : Amb n) (w y - w x)‖ ≤ 2 * G * (B + l ^ 2 * U) := by
    have h := P.proj_sub_le hM (e := (V x : Amb n)) (norm_eq_of_mem_sphere (V x))
      (K := E * l) fun k hk => hspin k hk.le
    simp only [h0, hr] at h
    refine h.trans ?_
    have h2 : (∑ k ∈ Finset.range r, edgeVariation (Bg.ambientConfig V) (v k)) * M * (E * l) ≤
        E * l * M * (E * l) := by gcongr
    refine (add_le_add hd0 h2).trans ?_
    have e1 : E * B ≤ E ^ 3 * F * B := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ E ^ 3) hF
      exact mul_le_mul_of_nonneg_right ((hE1.trans hE2).trans this) hB
    have e2 : E ^ 2 * F * (l ^ 2 * U) ≤ E ^ 3 * F * (l ^ 2 * U) := by gcongr
    have e3 : E ^ 3 * F * B * l ^ 2 ≤ E ^ 3 * F * B :=
      mul_le_of_le_one_right (by positivity) hl2
    have heq : E * l * M * (E * l) =
        E ^ 2 * F * (l ^ 2 * U) + E ^ 3 * F * B * l ^ 2 := by
      rw [hMdef]
      ring
    have h0' : 0 ≤ E ^ 3 * F * (l ^ 2 * U) := by positivity
    rw [hG, heq]
    linarith
  have hvel : ‖w y - w x‖ ≤ 2 * (E ^ 2 * F) * (B + l * U) := by
    have h := P.velocity_sub_le hM
    simp only [h0, hr] at h
    refine h.trans ?_
    have h2 : (∑ k ∈ Finset.range r, edgeVariation (Bg.ambientConfig V) (v k)) * M ≤
        E * l * M := by gcongr
    refine (add_le_add hd0 h2).trans ?_
    have e1 : E * B ≤ E ^ 2 * F * B := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ E ^ 2) hF
      exact mul_le_mul_of_nonneg_right (hE1.trans this) hB
    have e2 : E * F * (l * U) ≤ E ^ 2 * F * (l * U) := by gcongr
    have e3 : E ^ 2 * F * B * l ≤ E ^ 2 * F * B := mul_le_of_le_one_right (by positivity) hl
    have heq : E * l * M = E * F * (l * U) + E ^ 2 * F * B * l := by
      rw [hMdef]
      ring
    have h0' : 0 ≤ E ^ 2 * F * (l * U) := by positivity
    rw [heq]
    linarith
  refine ⟨hproj, ?_, ?_⟩
  · have hid : inner ℝ (V x : Amb n) (w y) + inner ℝ (w x) (V y : Amb n) =
        inner ℝ ((V x : Amb n) - V y) (w y - w x) := by
      have h2 : inner ℝ (V y : Amb n) (w y) = 0 := hw y
      have h3 : inner ℝ (V x : Amb n) (w x) = 0 := hw x
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h2, h3,
        real_inner_comm (V y : Amb n) (w x)]
      ring
    rw [hid]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev]
    refine (mul_le_mul hy hvel (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hG]
    ring
  · refine hy.trans (mul_le_mul_of_nonneg_right ?_ hl0)
    rw [hG]
    have := le_mul_of_one_le_right (by positivity : 0 ≤ E ^ 3) hF
    exact (hE1.trans hE2).trans this

private theorem scalar_bound {B U l : ℝ} (hB : 0 ≤ B) (hU : 0 ≤ U) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    (B + l ^ 2 * U) ^ 2 + l ^ 2 * (B + l * U) ^ 2 + l ^ 2 * U * (B + l * U) ≤
      6 * (B ^ 2 + l ^ 3 * U ^ 2) := by
  have h2 : l ^ 2 ≤ 1 := pow_le_one₀ hl hl1
  have h4 : l ^ 4 ≤ l ^ 3 := pow_le_pow_of_le_one hl hl1 (by norm_num)
  have h3 : l ^ 3 ≤ l ^ 2 := pow_le_pow_of_le_one hl hl1 (by norm_num)
  have a1 : l ^ 2 * B ^ 2 ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg _) h2
  have a2 : l ^ 4 * U ^ 2 ≤ l ^ 3 * U ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have a3 : l ^ 3 * (B * U) ≤ l ^ 2 * (B * U) :=
    mul_le_mul_of_nonneg_right h3 (mul_nonneg hB hU)
  have a4 : 2 * (l ^ 2 * (B * U)) ≤ B ^ 2 + l ^ 4 * U ^ 2 := by
    have := two_mul_le_add_sq B (l ^ 2 * U)
    linear_combination this
  have a5 : 0 ≤ l ^ 3 * U ^ 2 := by positivity
  linear_combination a1 + 2 * a2 + 2 * a3 + (5 / 2) * a4 + (5 / 2) * a2 + (1 / 2) * a5 +
    (3 / 2) * sq_nonneg B

/-- L3343–3346: the squared difference of two velocities from the estimates at the two ends. -/
theorem pair_bound {e u y₁ y₂ v₁ v₂ : Amb n} (he : ‖e‖ = 1) {G B l : ℝ} (hG : 0 ≤ G)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hp₁ : ‖spinProj e (y₁ - u)‖ ≤ 2 * G * (B + l ^ 2 * ‖u‖))
    (hp₂ : ‖spinProj e (y₂ - u)‖ ≤ 2 * G * (B + l ^ 2 * ‖u‖))
    (ha₁ : |inner ℝ e y₁ + inner ℝ u v₁| ≤ 2 * G * l * (B + l * ‖u‖))
    (ha₂ : |inner ℝ e y₂ + inner ℝ u v₂| ≤ 2 * G * l * (B + l * ‖u‖))
    (hv₁ : ‖v₁ - e‖ ≤ G * l) (hv₂ : ‖v₂ - e‖ ≤ G * l) :
    |‖y₁ - y₂‖ ^ 2 - inner ℝ u (v₁ - v₂) ^ 2| ≤
      96 * G ^ 2 * (B ^ 2 + l ^ 3 * ‖u‖ ^ 2) := by
  set U := ‖u‖ with hUdef
  have hU : 0 ≤ U := norm_nonneg _
  set p := inner ℝ u (v₁ - v₂) with hpdef
  set a := (inner ℝ e y₁ + inner ℝ u v₁) - (inner ℝ e y₂ + inner ℝ u v₂) with hadef
  have hnormal : inner ℝ e (y₁ - y₂) = a - p := by
    rw [hadef, hpdef, inner_sub_right, inner_sub_right]
    ring
  set q := ‖spinProj e (y₁ - y₂)‖ with hqdef
  have hsplit : ‖y₁ - y₂‖ ^ 2 = q ^ 2 + (a - p) ^ 2 := by
    rw [hqdef, norm_proj_sq _ _ he, hnormal]
    ring
  have hq : q ≤ 4 * G * (B + l ^ 2 * U) := by
    have h : y₁ - y₂ = (y₁ - u) + (-1 : ℝ) • (y₂ - u) := by module
    rw [hqdef, h, proj_add, proj_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_neg, norm_one, one_mul]
    linarith
  have ha : |a| ≤ 4 * G * l * (B + l * U) := by
    rw [hadef]
    refine (abs_sub _ _).trans ?_
    linarith
  have hp : |p| ≤ 2 * G * l * U := by
    have h : ‖v₁ - v₂‖ ≤ 2 * (G * l) := by
      have := norm_sub_le_norm_sub_add_norm_sub v₁ e v₂
      rw [norm_sub_rev e v₂] at this
      linarith
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left h hU).trans_eq (by ring)
  have hq2 : q ^ 2 ≤ (4 * G * (B + l ^ 2 * U)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have ha2 : a ^ 2 ≤ (4 * G * l * (B + l * U)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hap : |a * p| ≤ 4 * G * l * (B + l * U) * (2 * G * l * U) := by
    rw [abs_mul]
    exact mul_le_mul ha hp (abs_nonneg _) (by positivity)
  have hmain : |‖y₁ - y₂‖ ^ 2 - p ^ 2| ≤ q ^ 2 + a ^ 2 + 2 * |a * p| := by
    have h : ‖y₁ - y₂‖ ^ 2 - p ^ 2 = q ^ 2 + a ^ 2 - 2 * (a * p) := by
      rw [hsplit]
      ring
    rw [h, abs_le]
    have h1 := le_abs_self (a * p)
    have h2 := neg_abs_le (a * p)
    constructor <;> linarith [sq_nonneg q, sq_nonneg a]
  refine hmain.trans ?_
  have h := mul_le_mul_of_nonneg_left (scalar_bound hB hU hl hl1)
    (by positivity : 0 ≤ 16 * G ^ 2)
  linear_combination hq2 + ha2 + 2 * hap + h

end SigmaModel.GradPathEstimates
