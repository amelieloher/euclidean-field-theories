module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# l.separatedtest, helper: moments of linear forms (13:412-420)

For two families of real random variables `f i` (under `μ`) and `g i` (under `ν`) whose moments of order two and
four are within `ε` of each other, the same moments of the linear forms `Σ_{i∈s} c_i f_i` are within
`(Σ|c|)ⁿ ε`; for a family `g` with the moments of a centred Gaussian vector of covariance `G` (Wick's formula),
the moments of the linear forms are given by the bilinear form `B` of `G`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.SeparatedTest

variable {Ω₁ Ω₂ I : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The linear form `Σ_{i∈s} c_i f_i`. -/
def lin (f : I → Ω₁ → ℝ) (s : Finset I) (c : I → ℝ) (x : Ω₁) : ℝ := ∑ i ∈ s, c i * f i x

/-- The moments of order two of `f` under `μ` and `g` under `ν` are within `ε` on `S`. -/
def Close2 (μ : Measure Ω₁) (ν : Measure Ω₂) (f : I → Ω₁ → ℝ) (g : I → Ω₂ → ℝ) (S : Set I) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Integrable (fun x => f i x * f j x) μ ∧ Integrable (fun x => g i x * g j x) ν ∧
    |∫ x, f i x * f j x ∂μ - ∫ x, g i x * g j x ∂ν| ≤ ε

/-- The moments of order four of `f` under `μ` and `g` under `ν` are within `ε` on `S`. -/
def Close4 (μ : Measure Ω₁) (ν : Measure Ω₂) (f : I → Ω₁ → ℝ) (g : I → Ω₂ → ℝ) (S : Set I) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
    Integrable (fun x => f i x * f j x * f k x * f l x) μ ∧
    Integrable (fun x => g i x * g j x * g k x * g l x) ν ∧
    |∫ x, f i x * f j x * f k x * f l x ∂μ - ∫ x, g i x * g j x * g k x * g l x ∂ν| ≤ ε

omit [MeasurableSpace Ω₁] in
private theorem lin_mul2 (f : I → Ω₁ → ℝ) (s₁ s₂ : Finset I) (c₁ c₂ : I → ℝ) (x : Ω₁) :
    lin f s₁ c₁ x * lin f s₂ c₂ x = ∑ i ∈ s₁, ∑ j ∈ s₂, c₁ i * c₂ j * (f i x * f j x) := by
  unfold lin
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [MeasurableSpace Ω₁] in
private theorem lin_mul4 (f : I → Ω₁ → ℝ) (s₁ s₂ s₃ s₄ : Finset I) (c₁ c₂ c₃ c₄ : I → ℝ) (x : Ω₁) :
    lin f s₁ c₁ x * lin f s₂ c₂ x * lin f s₃ c₃ x * lin f s₄ c₄ x =
      ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
        c₁ i * c₂ j * c₃ k * c₄ l * (f i x * f j x * f k x * f l x) := by
  unfold lin
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [MeasurableSpace Ω₁] in
private theorem sum_mul4 (s₁ s₂ s₃ s₄ : Finset I) (a b c d : I → ℝ) :
    (∑ i ∈ s₁, a i) * (∑ j ∈ s₂, b j) * (∑ k ∈ s₃, c k) * (∑ l ∈ s₄, d l) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄, a i * b j * c k * d l := by
  have h := lin_mul4 (Ω₁ := Unit) (fun i _ => (1 : ℝ)) s₁ s₂ s₃ s₄ a b c d ()
  simp only [lin, mul_one] at h
  exact h

private theorem prod_double {α β γ δ : Type} (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (A : α → β → ℝ) (B : γ → δ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, A i j) * (∑ k ∈ u, ∑ l ∈ v, B k l) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, A i j * B k l := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- Order two: integrability and the bound `(Σ|c₁|)(Σ|c₂|)ε`. -/
theorem lin2_close {μ : Measure Ω₁} {ν : Measure Ω₂} {f : I → Ω₁ → ℝ} {g : I → Ω₂ → ℝ} {S : Set I} {ε : ℝ}
    (h : Close2 μ ν f g S ε) {s₁ s₂ : Finset I} (h₁ : ∀ i ∈ s₁, i ∈ S) (h₂ : ∀ i ∈ s₂, i ∈ S)
    (c₁ c₂ : I → ℝ) :
    Integrable (fun x => lin f s₁ c₁ x * lin f s₂ c₂ x) μ ∧
    Integrable (fun x => lin g s₁ c₁ x * lin g s₂ c₂ x) ν ∧
    |∫ x, lin f s₁ c₁ x * lin f s₂ c₂ x ∂μ - ∫ x, lin g s₁ c₁ x * lin g s₂ c₂ x ∂ν| ≤
      (∑ i ∈ s₁, |c₁ i|) * (∑ i ∈ s₂, |c₂ i|) * ε := by
  have hf : ∀ i ∈ s₁, ∀ j ∈ s₂, Integrable (fun x => c₁ i * c₂ j * (f i x * f j x)) μ :=
    fun i hi j hj => (h i (h₁ i hi) j (h₂ j hj)).1.const_mul _
  have hg : ∀ i ∈ s₁, ∀ j ∈ s₂, Integrable (fun x => c₁ i * c₂ j * (g i x * g j x)) ν :=
    fun i hi j hj => (h i (h₁ i hi) j (h₂ j hj)).2.1.const_mul _
  simp_rw [lin_mul2]
  refine ⟨integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hf i hi j hj,
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hg i hi j hj, ?_⟩
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hf i hi j hj,
    integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hg i hi j hj,
    ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [integral_finsetSum _ fun j hj => hf i hi j hj, integral_finsetSum _ fun j hj => hg i hi j hj,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i (h₁ i hi) j (h₂ j hj)).2.2 (by positivity)

/-- Order four: integrability and the bound `Π(Σ|c_k|)ε`. -/
theorem lin4_close {μ : Measure Ω₁} {ν : Measure Ω₂} {f : I → Ω₁ → ℝ} {g : I → Ω₂ → ℝ} {S : Set I} {ε : ℝ}
    (h : Close4 μ ν f g S ε) {s₁ s₂ s₃ s₄ : Finset I} (h₁ : ∀ i ∈ s₁, i ∈ S) (h₂ : ∀ i ∈ s₂, i ∈ S)
    (h₃ : ∀ i ∈ s₃, i ∈ S) (h₄ : ∀ i ∈ s₄, i ∈ S) (c₁ c₂ c₃ c₄ : I → ℝ) :
    Integrable (fun x => lin f s₁ c₁ x * lin f s₂ c₂ x * lin f s₃ c₃ x * lin f s₄ c₄ x) μ ∧
    Integrable (fun x => lin g s₁ c₁ x * lin g s₂ c₂ x * lin g s₃ c₃ x * lin g s₄ c₄ x) ν ∧
    |∫ x, lin f s₁ c₁ x * lin f s₂ c₂ x * lin f s₃ c₃ x * lin f s₄ c₄ x ∂μ -
        ∫ x, lin g s₁ c₁ x * lin g s₂ c₂ x * lin g s₃ c₃ x * lin g s₄ c₄ x ∂ν| ≤
      (∑ i ∈ s₁, |c₁ i|) * (∑ i ∈ s₂, |c₂ i|) * (∑ i ∈ s₃, |c₃ i|) * (∑ i ∈ s₄, |c₄ i|) * ε := by
  have hf : ∀ i ∈ s₁, ∀ j ∈ s₂, ∀ k ∈ s₃, ∀ l ∈ s₄,
      Integrable (fun x => c₁ i * c₂ j * c₃ k * c₄ l * (f i x * f j x * f k x * f l x)) μ :=
    fun i hi j hj k hk l hl => (h i (h₁ i hi) j (h₂ j hj) k (h₃ k hk) l (h₄ l hl)).1.const_mul _
  have hg : ∀ i ∈ s₁, ∀ j ∈ s₂, ∀ k ∈ s₃, ∀ l ∈ s₄,
      Integrable (fun x => c₁ i * c₂ j * c₃ k * c₄ l * (g i x * g j x * g k x * g l x)) ν :=
    fun i hi j hj k hk l hl => (h i (h₁ i hi) j (h₂ j hj) k (h₃ k hk) l (h₄ l hl)).2.1.const_mul _
  simp_rw [lin_mul4]
  have If : ∀ i ∈ s₁, ∀ j ∈ s₂, ∀ k ∈ s₃, Integrable (fun x => ∑ l ∈ s₄,
      c₁ i * c₂ j * c₃ k * c₄ l * (f i x * f j x * f k x * f l x)) μ :=
    fun i hi j hj k hk => integrable_finsetSum _ fun l hl => hf i hi j hj k hk l hl
  have Ig : ∀ i ∈ s₁, ∀ j ∈ s₂, ∀ k ∈ s₃, Integrable (fun x => ∑ l ∈ s₄,
      c₁ i * c₂ j * c₃ k * c₄ l * (g i x * g j x * g k x * g l x)) ν :=
    fun i hi j hj k hk => integrable_finsetSum _ fun l hl => hg i hi j hj k hk l hl
  refine ⟨integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ fun k hk => If i hi j hj k hk,
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ fun k hk => Ig i hi j hj k hk, ?_⟩
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ fun k hk => If i hi j hj k hk,
    integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ fun k hk => Ig i hi j hj k hk,
    ← Finset.sum_sub_distrib]
  rw [sum_mul4, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => If i hi j hj k hk,
    integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => Ig i hi j hj k hk,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [integral_finsetSum _ fun k hk => If i hi j hj k hk,
    integral_finsetSum _ fun k hk => Ig i hi j hj k hk, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [integral_finsetSum _ fun l hl => hf i hi j hj k hk l hl,
    integral_finsetSum _ fun l hl => hg i hi j hj k hk l hl, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]
  have e : |c₁ i * c₂ j * c₃ k * c₄ l| = |c₁ i| * |c₂ j| * |c₃ k| * |c₄ l| := by
    simp only [abs_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_left (h i (h₁ i hi) j (h₂ j hj) k (h₃ k hk) l (h₄ l hl)).2.2 (by positivity)

/-- The bilinear form `Σ_{i∈s₁} Σ_{j∈s₂} c₁ᵢ c₂ⱼ G(i,j)`. -/
def bil (G : I → I → ℝ) (s₁ : Finset I) (c₁ : I → ℝ) (s₂ : Finset I) (c₂ : I → ℝ) : ℝ :=
  ∑ i ∈ s₁, ∑ j ∈ s₂, c₁ i * c₂ j * G i j

/-- Second moments of linear forms of a family with covariance `G`. -/
theorem lin2_gauss {ν : Measure Ω₂} {g : I → Ω₂ → ℝ} {G : I → I → ℝ}
    (h : ∀ i j, Integrable (fun x => g i x * g j x) ν ∧ ∫ x, g i x * g j x ∂ν = G i j)
    (s₁ s₂ : Finset I) (c₁ c₂ : I → ℝ) :
    ∫ x, lin g s₁ c₁ x * lin g s₂ c₂ x ∂ν = bil G s₁ c₁ s₂ c₂ := by
  simp_rw [lin_mul2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).1.const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).1.const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (h i j).2]

/-- Wick's formula for linear forms of a family whose moments of order four are given by Wick's formula. -/
theorem lin4_gauss {ν : Measure Ω₂} {g : I → Ω₂ → ℝ} {G : I → I → ℝ}
    (h : ∀ i j k l, Integrable (fun x => g i x * g j x * g k x * g l x) ν ∧
      ∫ x, g i x * g j x * g k x * g l x ∂ν = G i j * G k l + G i k * G j l + G i l * G j k)
    (s₁ s₂ s₃ s₄ : Finset I) (c₁ c₂ c₃ c₄ : I → ℝ) :
    ∫ x, lin g s₁ c₁ x * lin g s₂ c₂ x * lin g s₃ c₃ x * lin g s₄ c₄ x ∂ν =
      bil G s₁ c₁ s₂ c₂ * bil G s₃ c₃ s₄ c₄ + bil G s₁ c₁ s₃ c₃ * bil G s₂ c₂ s₄ c₄ +
        bil G s₁ c₁ s₄ c₄ * bil G s₂ c₂ s₃ c₃ := by
  simp_rw [lin_mul4]
  have hI : ∀ i j k l, Integrable (fun x => c₁ i * c₂ j * c₃ k * c₄ l * (g i x * g j x * g k x * g l x)) ν :=
    fun i j k l => (h i j k l).1.const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hI i j k l]
  have e : ∀ i j k l, ∫ x, c₁ i * c₂ j * c₃ k * c₄ l * (g i x * g j x * g k x * g l x) ∂ν =
      c₁ i * c₂ j * c₃ k * c₄ l * (G i j * G k l + G i k * G j l + G i l * G j k) := by
    intro i j k l
    rw [integral_const_mul, (h i j k l).2]
  have e2 : ∀ i, ∫ x, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
      c₁ i * c₂ j * c₃ k * c₄ l * (g i x * g j x * g k x * g l x) ∂ν =
      ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
        c₁ i * c₂ j * c₃ k * c₄ l * (G i j * G k l + G i k * G j l + G i l * G j k) := by
    intro i
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hI i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI i j k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hI i j k l]
    exact Finset.sum_congr rfl fun l _ => e i j k l
  simp_rw [e2]
  unfold bil
  rw [prod_double, prod_double, prod_double]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := s₄)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm (s := s₄)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Products of two linear forms of a family with integrable products are integrable. -/
theorem lin2_integrable {ν : Measure Ω₂} {g : I → Ω₂ → ℝ}
    (h : ∀ i j, Integrable (fun x => g i x * g j x) ν) (s₁ s₂ : Finset I) (c₁ c₂ : I → ℝ) :
    Integrable (fun x => lin g s₁ c₁ x * lin g s₂ c₂ x) ν := by
  simp_rw [lin_mul2]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).const_mul _

/-- Products of four linear forms of a family with integrable products are integrable. -/
theorem lin4_integrable {ν : Measure Ω₂} {g : I → Ω₂ → ℝ}
    (h : ∀ i j k l, Integrable (fun x => g i x * g j x * g k x * g l x) ν) (s₁ s₂ s₃ s₄ : Finset I)
    (c₁ c₂ c₃ c₄ : I → ℝ) :
    Integrable (fun x => lin g s₁ c₁ x * lin g s₂ c₂ x * lin g s₃ c₃ x * lin g s₄ c₄ x) ν := by
  simp_rw [lin_mul4]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (h i j k l).const_mul _

end YMFlow.M456.Proofs.SeparatedTest
