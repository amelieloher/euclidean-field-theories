module

public import YMFlow.M3.Statements.Slope
public import YMFlow.Lib.Misc.Misc06
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# l.annulus, helper: the moments of the cubic vertex (B:988-990, from l.vertex)

For the configurations `e(x) = (e₀, (x₁,i₁), (x₂,i₂))` of a cubic vertex with fixed directions:
* the sum of `[tʲ]Φ'''` vanishes (`zero_moment`; `Φ̂'''(0) = 0`);
* at `t = 0`, `Σ_x Φ'''_{e(x)} Σ_b k_b·(m_b - y) = Σ_σ sgn σ δ_{i_{σ0}i_{σ2}}(k_{σ0})_{i_{σ1}}𝔠` (`first_moment`; the
  derivative of `s ↦ Φ̂'''(sk)` at `0`, by differentiation under the sum, with the exponential decay of l.vertex).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- The configuration `(e₀, (x₁,i₁), (x₂,i₂))` of a cubic vertex. -/
def vcfg (e₀ : Link ℤ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : Fin 3 → Link ℤ := ![e₀, (x.1, i₁), (x.2, i₂)]

/-- The phase `Σ_b k_b·(m_b - y)` of the configuration. -/
def vth (e₀ : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (x : Pt ℤ × Pt ℤ) : ℝ :=
  ∑ b, ∑ a, k b a * (midpt (vcfg e₀ i₁ i₂ x b) a - centre3 (vcfg e₀ i₁ i₂ x) a)

/-- The size `|m₁ - m₀| + |m₂ - m₀|` of the configuration. -/
def vd (e₀ : Link ℤ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : ℝ :=
  enorm4 (midpt (x.1, i₁) - midpt e₀) + enorm4 (midpt (x.2, i₂) - midpt e₀)

private lemma abs_coord_le (v : Dir → ℝ) (a : Dir) : |v a| ≤ enorm4 v :=
  Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ a))


private lemma cen_le (p : Fin 3 → ℝ) (b : Fin 3) : |p b - (p 0 + p 1 + p 2) / 3| ≤ |p 1 - p 0| + |p 2 - p 0| := by
  have h1 := abs_le.1 (le_refl |p 1 - p 0|)
  have h2 := abs_le.1 (le_refl |p 2 - p 0|)
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [abs_le] <;>
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma vd_nonneg (e₀ : Link ℤ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : 0 ≤ vd e₀ i₁ i₂ x :=
  add_nonneg (YMFlow.Lib.Misc.enorm4_nonneg _) (YMFlow.Lib.Misc.enorm4_nonneg _)

/-- `|m_b - y|_a ≤ |m₁ - m₀| + |m₂ - m₀|`. -/
lemma offset_le (e₀ : Link ℤ) (i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) (b : Fin 3) (a : Dir) :
    |midpt (vcfg e₀ i₁ i₂ x b) a - centre3 (vcfg e₀ i₁ i₂ x) a| ≤ vd e₀ i₁ i₂ x := by
  have hc : centre3 (vcfg e₀ i₁ i₂ x) a =
      (midpt (vcfg e₀ i₁ i₂ x 0) a + midpt (vcfg e₀ i₁ i₂ x 1) a + midpt (vcfg e₀ i₁ i₂ x 2) a) / 3 := by
    simp only [centre3, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [hc]
  refine (cen_le (fun b => midpt (vcfg e₀ i₁ i₂ x b) a) b).trans ?_
  simp only [vcfg, vd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact add_le_add (by simpa using abs_coord_le (midpt (x.1, i₁) - midpt e₀) a)
    (by simpa using abs_coord_le (midpt (x.2, i₂) - midpt e₀) a)

/-- `|θ_k(x)| ≤ (Σ|k|)·(|m₁ - m₀| + |m₂ - m₀|)`. -/
lemma vth_le (e₀ : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (x : Pt ℤ × Pt ℤ) :
    |vth e₀ i₁ i₂ k x| ≤ (∑ b, ∑ a, |k b a|) * vd e₀ i₁ i₂ x := by
  unfold vth
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (offset_le e₀ i₁ i₂ x b a) (abs_nonneg _)

private lemma vinj (i₁ i₂ : Dir) :
    Function.Injective (fun x : Pt ℤ × Pt ℤ => (((x.1, i₁) : Link ℤ), ((x.2, i₂) : Link ℤ))) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1.1 h.2.1

/-- The basis directions `u_{α_b}`. -/
abbrev bas (α : Fin 3 → LieIdx N) : Fin 3 → Lie N := fun b => lieBasis N (α b)

/-- The facts of l.vertex used by l.annulus, for one unit vector: the exponential decay of the configurations
with fixed directions (bounded sums), the zero moments at every order, and the first moments at `t = 0`. -/
theorem vertex_facts {ε : ℝ} {K : Construction N ε} (hV : M3.Vertex.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q)
    (Fd : M2.PertFlow K q) : ∃ c C : ℝ, 0 < c ∧ ∀ X : Lie N, ‖X‖ = 1 →
    (∀ (j : Fin 3) (e₀ : Link ℤ) (i₁ i₂ : Dir) (α : Fin 3 → LieIdx N),
      Summable (fun x => Real.exp (c * vd e₀ i₁ i₂ x) *
        |taylorCoeff j (fun t => Phi3 (Fd.Winf 0).toLocalTerms X t (vcfg e₀ i₁ i₂ x) (bas α))|) ∧
      ∑' x, Real.exp (c * vd e₀ i₁ i₂ x) *
        |taylorCoeff j (fun t => Phi3 (Fd.Winf 0).toLocalTerms X t (vcfg e₀ i₁ i₂ x) (bas α))| ≤ C) ∧
    (∀ (j : Fin 3) (e₀ : Link ℤ) (i₁ i₂ : Dir) (Y : Fin 3 → Lie N),
      ∑' x, taylorCoeff j (fun t => Phi3 (Fd.Winf 0).toLocalTerms X t (vcfg e₀ i₁ i₂ x) Y) = 0) ∧
    (∀ (e₀ : Link ℤ) (i₁ i₂ : Dir) (α : Fin 3 → LieIdx N) (k : Fin 3 → Dir → ℝ),
      ∑' x, Phi3 (Fd.Winf 0).toLocalTerms X 0 (vcfg e₀ i₁ i₂ x) (bas α) * vth e₀ i₁ i₂ k x =
        ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (if (![e₀.2, i₁, i₂] : Fin 3 → Dir) (σ 0) = (![e₀.2, i₁, i₂] : Fin 3 → Dir) (σ 2) then
            k (σ 0) ((![e₀.2, i₁, i₂] : Fin 3 → Dir) (σ 1)) else 0) * cfrak (bas α 0) (bas α 1) (bas α 2)) := by
  obtain ⟨c, C, hc, hV⟩ := hV q hq Fd
  refine ⟨c, C, hc, fun X hX => ?_⟩
  obtain ⟨h1, -, -, h4, h5, -, h7⟩ := hV X hX
  set W0 := (Fd.Winf 0).toLocalTerms
  -- the decay along the configurations with fixed directions
  have hdec : ∀ (j : Fin 3) (e₀ : Link ℤ) (i₁ i₂ : Dir) (α : Fin 3 → LieIdx N),
      Summable (fun x => Real.exp (c * vd e₀ i₁ i₂ x) *
        |taylorCoeff j (fun t => Phi3 W0 X t (vcfg e₀ i₁ i₂ x) (bas α))|) ∧
      ∑' x, Real.exp (c * vd e₀ i₁ i₂ x) * |taylorCoeff j (fun t => Phi3 W0 X t (vcfg e₀ i₁ i₂ x) (bas α))| ≤ C := by
    intro j e₀ i₁ i₂ α
    obtain ⟨hs, hle⟩ := h4 j e₀ α
    have he : (fun x => Real.exp (c * vd e₀ i₁ i₂ x) *
        |taylorCoeff j (fun t => Phi3 W0 X t (vcfg e₀ i₁ i₂ x) (bas α))|) =
        (fun p : Link ℤ × Link ℤ => Real.exp (c * enorm4 (midpt p.1 - midpt e₀) + c * enorm4 (midpt p.2 - midpt e₀)) *
          |taylorCoeff j (fun t => Phi3 W0 X t ![e₀, p.1, p.2] fun b => lieBasis N (α b))|) ∘
          (fun x : Pt ℤ × Pt ℤ => (((x.1, i₁) : Link ℤ), ((x.2, i₂) : Link ℤ))) := by
      funext x; simp only [Function.comp_apply, vd, mul_add, vcfg]
    rw [he]
    refine ⟨hs.comp_injective (vinj i₁ i₂), le_trans (tsum_comp_le_tsum_of_inj hs (fun _ => ?_) (vinj i₁ i₂)) hle⟩
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  refine ⟨hdec, ?_, ?_⟩
  · -- zero moments: `Φ̂'''(0) = 0`
    intro j e₀ i₁ i₂ Y
    have a := (h1 j e₀ i₁ i₂ 0 Y).2.2.1
    have b := (h5 j e₀ i₁ i₂ Y).1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.cos_zero, mul_one] at a
    rw [b] at a
    exact a.symm
  · -- first moments: the derivative of `s ↦ Φ̂'''(sk)` at `0`
    intro e₀ i₁ i₂ α k
    set Φ : Pt ℤ × Pt ℤ → ℝ := fun x => Phi3 W0 X 0 (vcfg e₀ i₁ i₂ x) (bas α)
    set θ := vth e₀ i₁ i₂ k
    set K₀ := ∑ b, ∑ a, |k b a|
    have hΦ : Summable (fun x => Real.exp (c * vd e₀ i₁ i₂ x) * |Φ x|) := by
      have := (hdec 0 e₀ i₁ i₂ α).1
      simpa [taylorCoeff, Φ] using this
    have hu : Summable (fun x => |Φ x| * |θ x|) := by
      refine Summable.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun x => ?_)
        (hΦ.mul_left (K₀ / c))
      have h1 := vth_le e₀ i₁ i₂ k x
      have h2 : c * vd e₀ i₁ i₂ x ≤ Real.exp (c * vd e₀ i₁ i₂ x) := by
        linarith [Real.add_one_le_exp (c * vd e₀ i₁ i₂ x)]
      have hK : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : K₀ * vd e₀ i₁ i₂ x ≤ K₀ / c * Real.exp (c * vd e₀ i₁ i₂ x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        nlinarith [mul_le_mul_of_nonneg_left h2 hK]
      calc |Φ x| * |θ x| ≤ |Φ x| * (K₀ * vd e₀ i₁ i₂ x) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |Φ x| * (K₀ / c * Real.exp (c * vd e₀ i₁ i₂ x)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = K₀ / c * (Real.exp (c * vd e₀ i₁ i₂ x) * |Φ x|) := by ring
    have hΦ0 : Summable (fun x => |Φ x|) := by
      refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_) hΦ
      have : 1 ≤ Real.exp (c * vd e₀ i₁ i₂ x) := Real.one_le_exp (mul_nonneg hc.le (vd_nonneg _ _ _ _))
      nlinarith [abs_nonneg (Φ x)]
    -- the series and its derivative
    set g : Pt ℤ × Pt ℤ → ℝ → ℂ := fun x s => (Φ x : ℂ) * Complex.exp (Complex.I * ((s * θ x : ℝ) : ℂ))
    set g' : Pt ℤ × Pt ℤ → ℝ → ℂ := fun x s =>
      (Φ x : ℂ) * (Complex.exp (Complex.I * ((s * θ x : ℝ) : ℂ)) * (Complex.I * (θ x : ℂ)))
    have hg : ∀ x s, HasDerivAt (g x) (g' x s) s := by
      intro x s
      have h0 : HasDerivAt (fun s : ℝ => s * θ x) (θ x) s := by simpa using (hasDerivAt_id s).mul_const (θ x)
      exact ((h0.ofReal_comp.const_mul Complex.I).cexp).const_mul _
    have hg' : ∀ x s, ‖g' x s‖ ≤ |Φ x| * |θ x| := by
      intro x s
      simp only [g', norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
      rw [show Complex.I * ((s * θ x : ℝ) : ℂ) = ((s * θ x : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hg0 : Summable (fun x => g x 0) := by
      simp only [g, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact (Complex.summable_ofReal.2 (hΦ0.of_abs))
    have hD := hasDerivAt_tsum hu hg hg' hg0 0
    have hfun : (fun s : ℝ => Phi3hat W0 X 0 e₀ i₁ i₂ (s • k) (bas α)) = fun z => ∑' x, g x z := by
      funext s
      unfold Phi3hat
      refine tsum_congr fun x => ?_
      simp only [g, Φ, θ, vth, vcfg, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.mul_sum, mul_assoc]
    have hV' := h7 e₀ i₁ i₂ k (bas α)
    rw [hfun] at hV'
    have hu' := hV'.unique hD
    have hsum : ∑' x, g' x 0 = Complex.I * ((∑' x, Φ x * θ x : ℝ) : ℂ) := by
      simp only [g', zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      rw [Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      push_cast; ring
    rw [hsum] at hu'
    have := mul_left_cancel₀ Complex.I_ne_zero hu'
    exact (Complex.ofReal_injective this).symm

end YMFlow.M3.Proofs.Annulus
