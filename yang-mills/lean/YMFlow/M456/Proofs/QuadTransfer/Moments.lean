module

public import YMFlow.M456.Proofs.QuadTransfer.GaussSide2
public import YMFlow.M456.Statements.Local
import YMFlow.Lib.Misc.XR1

/-!
# l.quadtransfer: moments of the rooted variables

`ζ_{p,b} = Z_p·u_b` (`zv`) is `α^{1/2} F_{p,u_b}`, and `α^{1/2} c_x = Σ_s ε_s ζ_{p_s,b}` (`sqrt_mul_cfun`). The pair
moments of (l.movingmoments) (i), `l = 2`, extend to products of signed sums over lists of plaquettes
(`abs_moment_lists_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

variable {N : ℕ}

section Lists

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_list_sum {β : Type} (l : List β) (f : β → Ω → ℝ) (hf : ∀ b ∈ l, Integrable (f b) μ) :
    Integrable (fun ω => (l.map fun b => f b ω).sum) μ := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf b List.mem_cons_self).add (ih fun b' hb' => hf b' (List.mem_cons_of_mem _ hb'))

theorem integral_list_sum {β : Type} (l : List β) (f : β → Ω → ℝ) (hf : ∀ b ∈ l, Integrable (f b) μ) :
    ∫ ω, (l.map fun b => f b ω).sum ∂μ = (l.map fun b => ∫ ω, f b ω ∂μ).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hl : ∀ b' ∈ l, Integrable (f b') μ := fun b' hb' => hf b' (List.mem_cons_of_mem _ hb')
    rw [integral_add (hf b List.mem_cons_self) (integrable_list_sum l f hl), ih hl]

end Lists

theorem list_sum_mul_list_sum {β γ : Type} (l : List β) (l' : List γ) (f : β → ℝ) (g : γ → ℝ) :
    (l.map f).sum * (l'.map g).sum = (l.map fun b => (l'.map fun c => f b * g c).sum).sum := by
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
  rw [← List.sum_map_mul_left]

/-- `ζ_{p,b} = Z_p·u_b`, the root `0`. -/
def zv {L : ℕ+} (α : ℝ) (R : ℕ) (p : Plaq ℤ) (b : LieIdx N) (U : Field (Torus L) (SU N)) : ℝ :=
  inner ℝ (rootedPlaq α (0 : Pt (Torus L)) R U (plaqAt 0 p)) (lieBasis N b)

theorem zv_eq {L : ℕ+} (α : ℝ) (R : ℕ) (p : Plaq ℤ) (b : LieIdx N) (U : Field (Torus L) (SU N)) :
    zv α R p b U = Real.sqrt α * Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N b) U := by
  rw [zv, rootedPlaq, real_inner_smul_left]
  rfl

/-- `α^{1/2} c_x = Σ_s ε_s ζ_{p_s,b}`. -/
theorem sqrt_mul_cfun {L : ℕ+} (α : ℝ) (R : ℕ) (x : Link ℤ × LieIdx N) (U : Field (Torus L) (SU N)) :
    Real.sqrt α * cfun L R x U = ((stepsOf x.1).map fun s => (s.2 : ℝ) * zv α R s.1 x.2 U).sum := by
  rw [cfun_eq_sum, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [zv_eq]; ring

/-- The pair moments of (l.movingmoments) (i) for the plaquettes of `Y_R`. -/
def PairMom {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (A : Ω₀ → Field ℤ (Lie N)) (α : ℝ) (R : ℕ) (E : ℝ) : Prop :=
  ∀ (p p' : Plaq ℤ) (a a' : LieIdx N), PlaqWithin (InCube 0 R) p → PlaqWithin (InCube 0 R) p' →
    Integrable (fun U => zv α R p a U * zv α R p' a' U) μ ∧
    Integrable (fun ω => gv p a (A ω) * gv p' a' (A ω)) P ∧
    |∫ U, zv α R p a U * zv α R p' a' U ∂μ - ∫ ω, gv p a (A ω) * gv p' a' (A ω) ∂P| ≤ E

theorem plaqWithin_theta {R : ℕ} {β : ℝ} (hR : (R : ℝ) ≤ β) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) :
    PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ β) p := by
  intro k
  have h : ∀ x : Pt ℤ, InCube 0 R x → ∀ i, ((|x i| : ℤ) : ℝ) ≤ β := fun x hx i => by
    have := hx i
    simp only [Pi.zero_apply, sub_zero] at this
    exact (by exact_mod_cast this : ((|x i| : ℤ) : ℝ) ≤ R).trans hR
  exact ⟨h _ (hp k).1, h _ (hp k).2⟩

/-- **The pair moments from (l.movingmoments) (i).** -/
theorem pairMom_of {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))} {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {α : ℝ} {R : ℕ} {E : ℝ} (hR1 : 1 ≤ R)
    (hRL : 4 * R < (L : ℕ)) (hRα : (R : ℝ) ≤ α ^ theta0)
    (hMM : ∀ (l : ℕ), (l = 2 ∨ l = 4) → ∀ (r : ℕ) (qs : Fin l → Plaq ℤ) (as : Fin l → LieIdx N),
          1 ≤ r → 4 * r < (L : ℕ) → (∀ i, PlaqWithin (InCube 0 r) (qs i)) →
          (∀ i, PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) (qs i)) →
          Integrable (fun U => ∏ i, inner ℝ (rootedPlaq α (0 : Pt (Torus L)) r U (plaqAt 0 (qs i)))
            (lieBasis N (as i))) μ ∧
          Integrable (fun ω => ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) P ∧
          |∫ U, ∏ i, inner ℝ (rootedPlaq α (0 : Pt (Torus L)) r U (plaqAt 0 (qs i))) (lieBasis N (as i)) ∂μ -
              ∫ ω, ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω) ∂P| ≤ E) :
    PairMom μ P A α R E := by
  intro p p' a a' hp hp'
  have h := hMM 2 (Or.inl rfl) R ![p, p'] ![a, a'] hR1 hRL (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> exact plaqWithin_theta hRα (by assumption))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- **Moments of products of signed sums.** -/
theorem abs_moment_lists_le {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))} {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {α : ℝ} {R : ℕ} {E : ℝ} (hM : PairMom μ P A α R E)
    (l l' : List (Plaq ℤ × ℤ)) (hl : ∀ s ∈ l, PlaqWithin (InCube 0 R) s.1 ∧ (s.2 = 1 ∨ s.2 = -1))
    (hl' : ∀ s ∈ l', PlaqWithin (InCube 0 R) s.1 ∧ (s.2 = 1 ∨ s.2 = -1)) (a a' : LieIdx N) :
    Integrable (fun U => (l.map fun s => (s.2 : ℝ) * zv α R s.1 a U).sum *
      (l'.map fun s => (s.2 : ℝ) * zv α R s.1 a' U).sum) μ ∧
    Integrable (fun ω => (l.map fun s => (s.2 : ℝ) * gv s.1 a (A ω)).sum *
      (l'.map fun s => (s.2 : ℝ) * gv s.1 a' (A ω)).sum) P ∧
    |∫ U, (l.map fun s => (s.2 : ℝ) * zv α R s.1 a U).sum *
        (l'.map fun s => (s.2 : ℝ) * zv α R s.1 a' U).sum ∂μ -
      ∫ ω, (l.map fun s => (s.2 : ℝ) * gv s.1 a (A ω)).sum *
        (l'.map fun s => (s.2 : ℝ) * gv s.1 a' (A ω)).sum ∂P| ≤ l.length * l'.length * E := by
  have hsign : ∀ s ∈ l, ∀ t ∈ l', |(s.2 : ℝ) * t.2| = 1 := fun s hs t ht => by
    rcases (hl s hs).2 with h | h <;> rcases (hl' t ht).2 with h' | h' <;> simp [h, h']
  simp_rw [list_sum_mul_list_sum]
  have hint1 : ∀ s ∈ l, ∀ t ∈ l', Integrable (fun U => (s.2 : ℝ) * zv α R s.1 a U * ((t.2 : ℝ) *
      zv α R t.1 a' U)) μ := fun s hs t ht => by
    have := ((hM s.1 t.1 a a' (hl s hs).1 (hl' t ht).1).1).const_mul ((s.2 : ℝ) * t.2)
    exact this.congr (Filter.Eventually.of_forall fun U => by ring)
  have hint2 : ∀ s ∈ l, ∀ t ∈ l', Integrable (fun ω => (s.2 : ℝ) * gv s.1 a (A ω) * ((t.2 : ℝ) *
      gv t.1 a' (A ω))) P := fun s hs t ht => by
    have := ((hM s.1 t.1 a a' (hl s hs).1 (hl' t ht).1).2.1).const_mul ((s.2 : ℝ) * t.2)
    exact this.congr (Filter.Eventually.of_forall fun U => by ring)
  have hi1 : ∀ s ∈ l, Integrable (fun U => (l'.map fun t => (s.2 : ℝ) * zv α R s.1 a U * ((t.2 : ℝ) *
      zv α R t.1 a' U)).sum) μ := fun s hs => integrable_list_sum l' _ fun t ht => hint1 s hs t ht
  have hi2 : ∀ s ∈ l, Integrable (fun ω => (l'.map fun t => (s.2 : ℝ) * gv s.1 a (A ω) * ((t.2 : ℝ) *
      gv t.1 a' (A ω))).sum) P := fun s hs => integrable_list_sum l' _ fun t ht => hint2 s hs t ht
  refine ⟨integrable_list_sum l _ hi1, integrable_list_sum l _ hi2, ?_⟩
  rw [integral_list_sum l _ hi1, integral_list_sum l _ hi2, Lib.Misc.list_sum_sub]
  refine (abs_list_sum_le _ _).trans ?_
  have hb : ∀ s ∈ l, |(∫ U, (l'.map fun t => (s.2 : ℝ) * zv α R s.1 a U * ((t.2 : ℝ) *
      zv α R t.1 a' U)).sum ∂μ) - ∫ ω, (l'.map fun t => (s.2 : ℝ) * gv s.1 a (A ω) * ((t.2 : ℝ) *
      gv t.1 a' (A ω))).sum ∂P| ≤ l'.length * E := by
    intro s hs
    rw [integral_list_sum l' _ fun t ht => hint1 s hs t ht, integral_list_sum l' _ fun t ht => hint2 s hs t ht,
      Lib.Misc.list_sum_sub]
    refine (abs_list_sum_le _ _).trans (list_sum_le_length_mul _ _ fun t ht => ?_)
    have e1 : ∫ U, (s.2 : ℝ) * zv α R s.1 a U * ((t.2 : ℝ) * zv α R t.1 a' U) ∂μ =
        ((s.2 : ℝ) * t.2) * ∫ U, zv α R s.1 a U * zv α R t.1 a' U ∂μ := by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    have e2 : ∫ ω, (s.2 : ℝ) * gv s.1 a (A ω) * ((t.2 : ℝ) * gv t.1 a' (A ω)) ∂P =
        ((s.2 : ℝ) * t.2) * ∫ ω, gv s.1 a (A ω) * gv t.1 a' (A ω) ∂P := by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    rw [e1, e2, ← mul_sub, abs_mul, hsign s hs t ht, one_mul]
    exact (hM s.1 t.1 a a' (hl s hs).1 (hl' t ht).1).2.2
  refine (list_sum_le_length_mul _ _ hb).trans (le_of_eq ?_)
  ring

end YMFlow.M456.Proofs.QuadTransfer
