module

public import SigmaModel.Proofs.Obs.Energy.Geometry
import SigmaModel.Proofs.Obs.Fold.FoldBound
import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import Mathlib.Tactic.Linarith

/-! Exponential estimates for the gradient and truncated root of `PrecisionBounds` (L1239–L1242). -/

public section

namespace SigmaModel.ObsEnergy

variable {G : Type} [AddCommGroup G]

/-- The quotient distance is nonnegative. -/
theorem dist_nonneg (T : Periods G) (x y : G) : 0 ≤ T.dist x y := by
  have : Nonempty {z : Lattice // T.proj z = y - x} := ⟨⟨_, T.proj_lift _⟩⟩
  exact le_ciInf fun _ => Real.sqrt_nonneg _

private theorem dist_self (T : Periods G) (x : G) : T.dist x x = 0 :=
  le_antisymm ((dist_le T (z := 0) (by simp)).trans (by simp [euclNorm])) (dist_nonneg T x x)

/-- The quotient distance is symmetric. -/
theorem dist_symm (T : Periods G) (x y : G) : T.dist x y = T.dist y x := by
  have h (a b : G) : T.dist a b ≤ T.dist b a := by
    have : Nonempty {z : Lattice // T.proj z = a - b} := ⟨⟨_, T.proj_lift _⟩⟩
    apply le_ciInf
    intro z
    rw [← euclNorm_neg z.val]
    apply dist_le T
    rw [map_neg, z.property, neg_sub]
  exact le_antisymm (h x y) (h y x)

/-- The quotient distance obeys the triangle inequality. -/
theorem dist_triangle (T : Periods G) (x y z : G) :
    T.dist x z ≤ T.dist x y + T.dist y z := by
  have : Nonempty {w : Lattice // T.proj w = y - x} := ⟨⟨_, T.proj_lift _⟩⟩
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro w
  exact sub_le_iff_le_add.mpr (dist_move T z w.property)

/-- Every elementary step on the plane has length one. -/
theorem unit_length (μ : Fin 2) : euclNorm (unitStep μ) = 1 := by
  fin_cases μ <;> simp [euclNorm, unitStep]

/-- Gradient rows are supported within one step of their base. -/
theorem grad_range (T : Periods G) (e : EdgeOf G) (x : G)
    (h : gradKer T.step e x ≠ 0) : T.dist e.1 x ≤ 1 := by
  rcases gradKer_ne_zero h with rfl | rfl
  · rw [dist_self]
    norm_num
  · rw [← unit_length e.2]
    exact dist_le T (by simp [Periods.step])

/-- A finite support and a pointwise bound give an absolute sum bound. -/
theorem sum_of_support {I : Type} (b : I → ℝ) (S : Finset I) {M N : ℝ}
    (hz : ∀ i ∉ S, b i = 0) (hM : 0 ≤ M) (hN : (S.card : ℝ) ≤ N)
    (hb : ∀ i ∈ S, b i ≤ M) : Summable b ∧ (∑' i, b i) ≤ N * M := by
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  calc
    _ ≤ ∑ i ∈ S, M := Finset.sum_le_sum hb
    _ = (S.card : ℝ) * M := by simp
    _ ≤ N * M := mul_le_mul_of_nonneg_right hN hM

private theorem grad_norm_le (s : Fin 2 → G) (e : EdgeOf G) (x : G) :
    ‖gradKer s e x‖ ≤ 1 := by
  unfold gradKer
  split_ifs <;> norm_num

/-- Exponential row and column bounds of the elementary gradient. -/
theorem grad_bound (T : Periods G) {a : ℝ} (ha : 0 ≤ a) :
    KernelLe (fun e : EdgeOf G => T.dist e.1) a (gradKer T.step)
      (2 * Real.exp a) (4 * Real.exp a) := by
  classical
  have h (e : EdgeOf G) (x : G) :
      Real.exp (a * T.dist e.1 x) * ‖gradKer T.step e x‖ ≤ Real.exp a := by
    by_cases hz : gradKer T.step e x = 0
    · simp [hz, (Real.exp_pos a).le]
    · calc
        _ ≤ Real.exp (a * T.dist e.1 x) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (grad_norm_le _ _ _)
        _ ≤ _ := Real.exp_le_exp.mpr (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (grad_range T e x hz) ha)
  constructor
  · intro e
    let S : Finset G := {e.1, e.1 + T.step e.2}
    refine sum_of_support _ S (fun x hx => ?_) (Real.exp_pos _).le ?_ (fun x _ => h e x)
    · rw [show gradKer T.step e x = 0 from by
        by_contra hn
        exact hx (by simpa [S] using gradKer_ne_zero hn), norm_zero, mul_zero]
    · dsimp [S]
      exact_mod_cast Finset.card_insert_le _ _
  · intro x
    let b : Fin 2 × Fin 2 → EdgeOf G :=
      fun p => (if p.1 = 0 then x else x - T.step p.2, p.2)
    let S := Finset.univ.image b
    refine sum_of_support _ S (fun e he => ?_) (Real.exp_pos _).le ?_ (fun e _ => h e x)
    · have hz : gradKer T.step e x = 0 := by
        by_contra hn
        apply he
        apply Finset.mem_image.mpr
        rcases gradKer_ne_zero hn with h₀ | h₁
        · exact ⟨(0, e.2), Finset.mem_univ _, by simp [b, h₀]⟩
        · exact ⟨(1, e.2), Finset.mem_univ _, by simp [b, h₁]⟩
      simp [hz]
    · have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := b)
      norm_num at hc
      exact_mod_cast hc

private theorem edge_fibre (T : Periods G) (e f : EdgeOf Lattice) :
    (T.proj e.1, e.2) = (T.proj f.1, f.2) ↔
      ∃ p : T.proj.ker, ((p : Lattice) + e.1, e.2) = f := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine ⟨⟨f.1 - e.1, ?_⟩, Prod.ext (sub_add_cancel _ _) h₂⟩
    change T.proj (f.1 - e.1) = 0
    simp [h₁]
  · rintro ⟨p, hp⟩
    rw [← hp, map_add]
    have h : T.proj (p : Lattice) = 0 := p.property
    simp [h]

/-- Truncation and folding preserve the exponential bounds of the root. -/
theorem folded_root_bound {G' : Type} [AddCommGroup G'] (T : Periods G) (T' : Periods G')
    {O : StepOps Lattice Lattice} {g : StepGrid} {ε : EdgeCoef} {c B : ℝ}
    (he : O.root = edgeKer ε) (hc : 0 ≤ c)
    (hB : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c O.root B B)
    (s : ℝ) : KernelLe (fun e f : EdgeOf G => T.dist e.1 f.1) c
      ((O.trunc g s).fold T T').root B B := by
  let : AddAction T.proj.ker (EdgeOf Lattice) :=
    { vadd := fun p e => ((p : Lattice) + e.1, e.2)
      zero_vadd := fun e => by change (0 + e.1, e.2) = e; simp
      add_vadd := fun p q e => by
        change (((p : Lattice) + q) + e.1, e.2) = ((p : Lattice) + (q + e.1), e.2)
        rw [add_assoc] }
  let le (e : EdgeOf G) : EdgeOf Lattice := (T.lift e.1, e.2)
  let pe (e : EdgeOf Lattice) : EdgeOf G := (T.proj e.1, e.2)
  have hle (e f : EdgeOf Lattice) : ‖(O.trunc g s).root e f‖ ≤ ‖O.root e f‖ := by
    change ‖if euclNorm (e.1 - f.1) ≤ s then O.root e f else 0‖ ≤ _
    split_ifs <;> simp
  refine FoldBound.proof T.proj.ker _ _ _ _ le pe pe ((O.trunc g s).root)
    (fun e f => euclNorm (e.1 - f.1)) (fun e f => T.dist e.1 f.1) c B B hc
    (fun e => by simp [le, pe, T.proj_lift]) (edge_fibre T) (edge_fibre T)
    (fun e => ⟨le e, by simp [pe, le, T.proj_lift]⟩) ?_ ?_ ?_ ?_
  · intro p e h
    change ((p : Lattice) + e.1, e.2) = e at h
    apply Subtype.ext
    exact add_right_cancel (show (p : Lattice) + e.1 = (0 : Lattice) + e.1 by
      simpa only [zero_add] using congrArg Prod.fst h)
  · intro p e f
    have hd (x y : Lattice) : (p : Lattice) + x - (p + y) = x - y := by abel
    change (if euclNorm ((p : Lattice) + e.1 - (p + f.1)) ≤ s then
      O.root ((p : Lattice) + e.1, e.2) ((p : Lattice) + f.1, f.2) else 0) =
      (if euclNorm (e.1 - f.1) ≤ s then O.root e f else 0)
    simp only [he, edgeKer]
    rw [hd, hd]
  · intro e f
    rw [← euclNorm_neg (e.1 - f.1), neg_sub]
    exact dist_le T (by simp [pe, map_sub])
  · constructor
    · intro e
      have h := hB.1 e
      have hl (f : EdgeOf Lattice) := mul_le_mul_of_nonneg_left (hle e f)
        (Real.exp_pos (c * euclNorm (e.1 - f.1))).le
      have hs := h.1.of_nonneg_of_le (fun _ => by positivity) hl
      exact ⟨hs, (hs.tsum_le_tsum hl h.1).trans h.2⟩
    · intro f
      have h := hB.2 f
      have hl (e : EdgeOf Lattice) := mul_le_mul_of_nonneg_left (hle e f)
        (Real.exp_pos (c * euclNorm (e.1 - f.1))).le
      have hs := h.1.of_nonneg_of_le (fun _ => by positivity) hl
      exact ⟨hs, (hs.tsum_le_tsum hl h.1).trans h.2⟩

/-- Products retain weighted row and column bounds when all indices have site bases. -/
theorem weighted_mul (T : Periods G) {X Y Z : Type}
    (x : X → G) (y : Y → G) (z : Z → G) {a rK cK rJ cJ : ℝ}
    {K : X → Y → ℝ} {J : Y → Z → ℝ} (ha : 0 ≤ a)
    (hrK : 0 ≤ rK) (hcK : 0 ≤ cK) (hrJ : 0 ≤ rJ) (hcJ : 0 ≤ cJ)
    (hK : KernelLe (fun i j => T.dist (x i) (y j)) a K rK cK)
    (hJ : KernelLe (fun j k => T.dist (y j) (z k)) a J rJ cJ) :
    (∀ i k, Summable (fun j => ‖K i j * J j k‖)) ∧
      KernelLe (fun i k => T.dist (x i) (z k)) a (kerMul K J) (rK * rJ) (cK * cJ) := by
  exact Bg.KernelProduct.proof X Y Z ℝ
    (fun i j => T.dist (x i) (y j)) (fun j k => T.dist (y j) (z k))
    (fun i k => T.dist (x i) (z k)) a K J rK cK rJ cJ ha hrK hcK hrJ hcJ
    (fun _ _ => dist_nonneg T _ _) (fun _ _ => dist_nonneg T _ _)
    (fun _ _ _ => dist_triangle T _ _ _) hK hJ

/-- The row and column bounds can be enlarged. -/
theorem kernel_mono {X Y : Type} {D : X → Y → ℝ} {d : X → Y → ℝ} {a r c R C : ℝ}
    (h : KernelLe d a D r c) (hr : r ≤ R) (hc : c ≤ C) : KernelLe d a D R C :=
  ⟨fun x => ⟨(h.1 x).1, (h.1 x).2.trans hr⟩, fun y => ⟨(h.2 y).1, (h.2 y).2.trans hc⟩⟩

/-- Scaling a kernel scales each of its absolute bounds. -/
theorem kernel_scale {X Y : Type} {D : X → Y → ℝ} {d : X → Y → ℝ} {a r c t : ℝ}
    (ht : 0 ≤ t) (h : KernelLe d a D r c) :
    KernelLe d a (fun x y => t * D x y) (t * r) (t * c) := by
  have hsum {I : Type} (w f : I → ℝ) (b : ℝ)
      (hs : Summable (fun i => w i * ‖f i‖) ∧ (∑' i, w i * ‖f i‖) ≤ b) :
      Summable (fun i => w i * ‖t * f i‖) ∧ (∑' i, w i * ‖t * f i‖) ≤ t * b := by
    have he (i : I) : w i * ‖t * f i‖ = t * (w i * ‖f i‖) := by
      rw [norm_mul, Real.norm_of_nonneg ht, mul_left_comm]
    simp only [he, tsum_mul_left]
    exact ⟨hs.1.mul_left _, mul_le_mul_of_nonneg_left hs.2 ht⟩
  exact ⟨fun x => hsum _ _ _ (h.1 x), fun y => hsum _ _ _ (h.2 y)⟩

/-- Absolute row and column bounds add. -/
theorem kernel_add {X Y : Type} {D J : X → Y → ℝ} {d : X → Y → ℝ} {a r c R C : ℝ}
    (hD : KernelLe d a D r c) (hJ : KernelLe d a J R C) :
    KernelLe d a (fun x y => D x y + J x y) (r + R) (c + C) := by
  have hsum {I : Type} (w f g : I → ℝ) (b t : ℝ) (hw : ∀ i, 0 ≤ w i)
      (hf : Summable (fun i => w i * ‖f i‖) ∧ (∑' i, w i * ‖f i‖) ≤ b)
      (hg : Summable (fun i => w i * ‖g i‖) ∧ (∑' i, w i * ‖g i‖) ≤ t) :
      Summable (fun i => w i * ‖f i + g i‖) ∧ (∑' i, w i * ‖f i + g i‖) ≤ b + t := by
    have hle (i : I) : w i * ‖f i + g i‖ ≤ w i * ‖f i‖ + w i * ‖g i‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i)
    have hs := (hf.1.add hg.1).of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) hle
    refine ⟨hs, (hs.tsum_le_tsum hle (hf.1.add hg.1)).trans ?_⟩
    rw [hf.1.tsum_add hg.1]
    exact add_le_add hf.2 hg.2
  exact ⟨fun x => hsum _ _ _ _ _ (fun _ => (Real.exp_pos _).le) (hD.1 x) (hJ.1 x),
    fun y => hsum _ _ _ _ _ (fun _ => (Real.exp_pos _).le) (hD.2 y) (hJ.2 y)⟩

/-- A rectangular kernel and its transpose give a weighted Gram bound. -/
theorem weighted_gram (T : Periods G) {R : Type} (b : R → G)
    {D : R → G → ℝ} {a r c : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hD : KernelLe (fun ρ x => T.dist (b ρ) x) a D r c) :
    (∀ x y, Summable fun ρ => D ρ x * D ρ y) ∧
      KernelLe T.dist a (kerMul (kerT D) D) (c * r) (c * r) := by
  have ht : KernelLe (fun x ρ => T.dist x (b ρ)) a (kerT D) c r := by
    constructor
    · intro x
      simpa only [kerT, dist_symm T x] using hD.2 x
    · intro ρ
      simpa only [kerT, dist_symm T (b ρ)] using hD.1 ρ
  obtain ⟨hs, h⟩ := weighted_mul T id b id ha hc hr hr hc ht hD
  exact ⟨fun x y => (hs x y).of_norm, kernel_mono h le_rfl (mul_comm r c).le⟩

end SigmaModel.ObsEnergy
