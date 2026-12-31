module

public import SigmaModel.Proofs.Spin.SameAncestor.Coefficients
public import SigmaModel.Proofs.Spin.Source.Parity
public import SigmaModel.Proofs.Spin.Source.HarmonicCoefficients
public import SigmaModel.Proofs.Spin.Source.PolynomialGlobal
public import SigmaModel.Proofs.Spin.Source.ZeroCoefficient
public import SigmaModel.Proofs.Spin.Harmonic.Expansion

/-! L3727: the signed vector Taylor series has polynomial coefficients
with the same common-centre defect bound in degrees one through four. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg SpinContraction SpinSource
open scoped RealInnerProductSpace

/-- Every signed chart coefficient transforms with its Taylor parity. -/
theorem signed_jet_parity {X U : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (e : Sph n) (σ : ℝ) (p : U → X → ℝ) (s : Finset U)
    (u : U → ℝ) (j k : ℕ) (z y : X × Fin n → ℝ) (hodd : Odd (j+k)) :
    inner ℝ (∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) j z)
      (∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) k y) = 0 := by
  let R := (ℝ ∙ (e : Amb n)).reflection
  let T := tensorRotationIsometry (l := l) R
  let A := ∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) j z
  let B := ∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) k y
  have hmap (m : ℕ) (q : X × Fin n → ℝ) :
      T (∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) m q) =
        (-1 : ℝ)^m • ∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) m q := by
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [map_smul]
    have h := harmonic_jet_reflection (l := l) hn e σ (p x) m q
    change T (spinHarmonicJet (l := l) e σ (p x) m q) = _ at h
    rw [h,smul_comm]
  have H := T.inner_map_map A B
  rw [hmap,hmap,real_inner_smul_left,real_inner_smul_right] at H
  change (-1:ℝ)^j*((-1:ℝ)^k*inner ℝ A B) = inner ℝ A B at H
  rw [← mul_assoc,← pow_add,hodd.neg_one_pow] at H
  linarith

/-- Choose a common rate and coefficient budget for the four Taylor orders. -/
theorem signed_jet_series (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
      ∀ {X U : Type} [Fintype X] (s : Finset U) (u : U → ℝ)
        (δ : ℝ), 0 ≤ δ → ∀ (d : X → X → ℝ) (o : X) (e : Sph n) (σ : ℝ),
        0 < σ → (∀ x, 0 ≤ d o x) →
        (∑ x ∈ s, |u x|) ≤ 1 → |∑ x ∈ s, u x| ≤ δ →
        ∀ p : U → X → ℝ,
          (∀ x ∈ s, (∑ y, p x y) = 1 ∧
            (∑ y, Real.exp (η * d o y) * |p x y|) ≤ K) →
          (∀ x ∈ s, ∀ y ∈ s,
            (∑ v, Real.exp (η * d o v) * |p x v - p y v|) ≤ δ) →
          ∃ A : ∀ m : ℕ, (Fin l → Fin n) → (Fin m → X × Fin n) → ℝ,
            (∀ m, m ≤ 4 → ∀ j z,
              (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
              spinWickEval (A m j) z = ∑ x ∈ s, u x * spinHarmonicJet e σ (p x) m z j) ∧
            ∀ m, m ≤ 4 → ∀ j, spinWickAnchor (fun v w : X × Fin n => d v.1 w.1) η'
              (o, (⟨0, by omega⟩ : Fin n)) (A m j) ≤ C*δ := by
  classical
  have h (m : Fin 5) := harmonic_jet_combination n l m.val hn hl (by omega) η K hη hK
  choose a C ha hC H using h
  let η' := Finset.univ.inf' Finset.univ_nonempty a
  let C' := ∑ m, C m
  have hη' : 0 < η' := by
    dsimp [η']
    rw [Finset.lt_inf'_iff]
    exact fun m _ => ha m
  have hC' : 0 < C' := Finset.sum_pos (fun m _ => hC m) Finset.univ_nonempty
  refine ⟨η',C',hη',hC',?_⟩
  intro X U _ s u δ hδ d o e σ hσ hd hu hm p hp hpair
  have hA (m : Fin 5) (j : Fin l → Fin n) :=
    H m s u δ hδ d o e σ hσ hd hu hm p hp hpair j
  choose A hEval hBound using hA
  let A' (m : ℕ) (j : Fin l → Fin n) : (Fin m → X × Fin n) → ℝ :=
    if hm : m ≤ 4 then A ⟨m, by omega⟩ j else 0
  refine ⟨A',?_,?_⟩
  · intro m hm j z hz
    simpa [A',hm] using hEval ⟨m,by omega⟩ j z hz
  · intro m hm j
    simp only [A',dite_eq_left hm]
    let m' : Fin 5 := ⟨m,by omega⟩
    have hrate : η' ≤ a m' := Finset.inf'_le _ (Finset.mem_univ m')
    have hC'' : C m' ≤ C' := Finset.single_le_sum (fun m _ => (hC m).le)
      (Finset.mem_univ m')
    refine le_trans ?_ ((hBound m' j).trans (mul_le_mul_of_nonneg_right hC'' hδ))
    unfold spinWickAnchor
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate
        (Finset.sum_nonneg fun k _ => hd (v k).1))) (abs_nonneg _)

/-- A uniform Taylor remainder survives any signed average of absolute
mass at most one, after subtracting its constant pole harmonic. -/
theorem signed_harmonic_taylor (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C b₀ : ℝ, ∃ d : ℕ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 ≤ σ → σ ≤ 2*(1+Real.log b) →
      ∀ {X U : Type} [Fintype X] (e : Sph n) (s : Finset U) (u : U → ℝ)
        (p : U → X → ℝ), (∑ x ∈ s, |u x|) ≤ 1 →
        (∀ x ∈ s, (∑ y, p x y) = 1 ∧ (∑ y, |p x y|) ≤ K) →
        let g := spinNoise b
        let f := fun z => ∑ x ∈ s, u x •
          (spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z)) -
            harmonic l (e : Amb n))
        let F := fun m z => ∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) m z
        ∀ z, (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ σ^18) →
          ‖f z - ∑ m ∈ Finset.Icc 1 4, g^m • F m z‖ ≤ C*g^5*σ^d := by
  obtain ⟨C,b₀,d,hC,hb₀,H⟩ := SpinHarmonicExpansion.proof n l hn hl K hK
  refine ⟨C,b₀,d,hC,hb₀,?_⟩
  intro b σ hb hσ hσ' X U _ e s u p hu hp g f F z hz
  have hset : Finset.range 5 = insert 0 (Finset.Icc 1 4) := by decide
  have h₁ (x : U) (hx : x ∈ s) :
      ‖spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z)) -
        harmonic l (e : Amb n) -
        ∑ m ∈ Finset.Icc 1 4, g^m • spinHarmonicJet (l := l) e σ (p x) m z‖
          ≤ C*g^5*σ^d := by
    have h := (H b σ hb hσ hσ' e (p x) (hp x hx).1 (hp x hx).2 z hz)
    have h' := le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
    change ‖spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z)) -
      ∑ m ∈ Finset.range 5, g^m • spinHarmonicJet (l := l) e σ (p x) m z‖ ≤ _ at h'
    rw [hset, Finset.sum_insert (by decide : (0:ℕ) ∉ Finset.Icc 1 4),pow_zero,one_smul,
      harmonic_jet_zero e σ (p x) (hp x hx).1,← sub_sub] at h'
    exact h'
  have he : f z - ∑ m ∈ Finset.Icc 1 4, g^m • F m z =
      ∑ x ∈ s, u x •
        (spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z)) -
          harmonic l (e : Amb n) -
          ∑ m ∈ Finset.Icc 1 4, g^m • spinHarmonicJet (l := l) e σ (p x) m z) := by
    simp only [f,F,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => smul_comm _ _ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ s, |u x| * (C*g^5*σ^d) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h₁ x hx) (abs_nonneg _)
    _ ≤ C*g^5*σ^d := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by
        have hgb : 0 ≤ g := inv_nonneg.mpr (Real.sqrt_nonneg _)
        positivity) hu

end SigmaModel.SpinSameAncestor
