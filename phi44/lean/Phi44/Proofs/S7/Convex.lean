module

public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7.Convex.Derivatives
import Mathlib.Tactic.Linarith

/-!
# Proposition 7.4: bounds at every field

The admissibility witness at zero gives the upper bounds. The lower bound uses the
reference pair in the statement and its separate allowance. The Poincaré inequality
then gives the estimate after adding the block average term (paper lines 889–891).
-/

open Filter Matrix
open scoped Matrix Topology

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private abbrev SiteMatrix (N : ℕ) := Matrix (TorusSite N) (TorusSite N) ℝ

private theorem sum_sq_eq_dot (f : TorusField N) : (∑ x, f x ^ 2) = f ⬝ᵥ f := by
  simp only [dotProduct, pow_two]

private theorem lap_form_nonneg (f : TorusField N) : 0 ≤ f ⬝ᵥ (-laplacian N *ᵥ f) := by
  rw [convex_laplacian_energy]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem schur_exp (hSchur : SchurTest.Stmt) (A : SiteMatrix N) {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B)
    (hA : ∀ x y, |A x y| ≤ B * Real.exp (-r * torusDist x y)) (f : TorusField N) :
    |f ⬝ᵥ (A *ᵥ f)| ≤ (B * convexExpMass r) * (f ⬝ᵥ f) := by
  have hrow (x : TorusSite N) : ∑ y, |A x y| ≤ B * convexExpMass r := calc
    _ ≤ ∑ y, B * Real.exp (-r * torusDist x y) := Finset.sum_le_sum fun y _ => hA x y
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (convex_sum_exp r hr x) hB
  have hcol (y : TorusSite N) : ∑ x, |A x y| ≤ B * convexExpMass r := calc
    _ ≤ ∑ x, B * Real.exp (-r * torusDist y x) :=
      Finset.sum_le_sum fun x _ => by rw [torusDist_comm y x]; exact hA x y
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (convex_sum_exp r hr y) hB
  have hM : 0 ≤ B * convexExpMass r := mul_nonneg hB (convexExpMass_pos hr).le
  have hh := hSchur (TorusSite N) (TorusSite N) A (fun _ => 1) (fun _ => 1)
    (B * convexExpMass r) (B * convexExpMass r) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (by simpa only [mul_one] using hrow) (by simpa only [mul_one] using hcol) f f
  rw [← sq, Real.sqrt_sq hM, mul_assoc, ← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    sum_sq_eq_dot] at hh
  exact hh

private theorem hessian_error (hSchur : SchurTest.Stmt) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (H₀ S : SiteMatrix N)
    (hA : ∀ x y, |H₀ x y - S x y| ≤ a * env r 1 ![x, y]) (f : TorusField N) :
    |f ⬝ᵥ (H₀ *ᵥ f) - f ⬝ᵥ (S *ᵥ f)| ≤
      ((convexExpMass (r / 2)) ^ 2 * a) * (f ⬝ᵥ f) := by
  have h := schur_exp hSchur (H₀ - S) (r := r / 2) (B := a * convexExpMass (r / 2))
    (by positivity) (mul_nonneg ha (convexExpMass_pos (by positivity)).le) ?_ f
  · rw [Matrix.sub_mulVec, dotProduct_sub] at h
    convert h using 1
    ring
  · intro x y
    exact (hA x y).trans (by
      rw [show -(r / 2) * torusDist x y = -r * torusDist x y / 2 by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (convex_env_pair r hr x y) ha)

private theorem curvature_lower {r γ δ Λ d c : ℝ}
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hδd : δ * d ≤ c / 2)
    (hd : ∀ (N : ℕ) [NeZero N] (w f : TorusField N), IsWeight w →
      -(f ⬝ᵥ (weightedLaplacian r w *ᵥ f)) ≤ d * (f ⬝ᵥ (-laplacian N *ᵥ f)))
    {D : SiteMatrix N} {w : TorusField N} (hw : IsWeight w)
    (hcurv : CurvatureBounds γ δ Λ r D w) (f : TorusField N) :
    -(c / 2) * (f ⬝ᵥ (-laplacian N *ᵥ f)) ≤ f ⬝ᵥ (D *ᵥ f) := by
  have hwq : 0 ≤ f ⬝ᵥ (Matrix.diagonal w *ᵥ f) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun x _ => by
      rw [show f x * (w x * f x) = w x * f x ^ 2 by ring]
      exact mul_nonneg (hw x).1 (sq_nonneg _)
  have hc := hcurv.1 f
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hc
  have hweighted := mul_le_mul_of_nonneg_left (hd N w f hw) hδ
  have hsmall := mul_le_mul_of_nonneg_right hδd (lap_form_nonneg f)
  linarith only [hc, hweighted, hsmall, mul_nonneg hγ hwq]

private theorem lower_at_field (hSchur : SchurTest.Stmt) {r c c₀ t a C : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (ht : 0 ≤ t) (hC : convexExpMass (r / 2) ^ 2 ≤ C)
    (hcpos : 0 ≤ c) (hc : 3 * c + c / 2 ≤ c₀)
    {A H₀ S : SiteMatrix N}
    (href : FormLE (c₀ • (-laplacian N + t • (1 : SiteMatrix N))) S)
    (hbase : ∀ x y, |H₀ x y - S x y| ≤ a * env r 1 ![x, y])
    (hcurv : ∀ f : TorusField N, -(c / 2) * (f ⬝ᵥ (-laplacian N *ᵥ f)) ≤ f ⬝ᵥ ((A - H₀) *ᵥ f))
    (f : TorusField N) :
    (3 * c) * (f ⬝ᵥ (-laplacian N *ᵥ f) + t * (f ⬝ᵥ f)) - C * a * (f ⬝ᵥ f) ≤
      f ⬝ᵥ (A *ᵥ f) := by
  have hn : 0 ≤ f ⬝ᵥ f := sum_sq_eq_dot f ▸ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hL := lap_form_nonneg f
  have hh := href f
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hh
  have herr := (neg_abs_le (f ⬝ᵥ (H₀ *ᵥ f) - f ⬝ᵥ (S *ᵥ f))).trans'
    (neg_le_neg ((hessian_error hSchur hr ha H₀ S hbase f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha) hn)))
  have hD := hcurv f
  rw [Matrix.sub_mulVec, dotProduct_sub] at hD
  have hcL := mul_le_mul_of_nonneg_right hc (add_nonneg hL (mul_nonneg ht hn))
  have hcL' := mul_nonneg (div_nonneg hcpos (show (0 : ℝ) ≤ 2 by norm_num)) (mul_nonneg ht hn)
  linarith only [hh, herr, hD, hcL, hcL']

public theorem boundsAtEveryField_of (h1 : GaussianReference.Stmt)
    (_h2 : GaussianReference.inequalities.Stmt) (h3 : BoundsAtEveryField.deltaw.Stmt)
    (h4 : BlockPoincare.Stmt) (h5 : SchurTest.Stmt) : BoundsAtEveryField.Stmt := by
  obtain ⟨c₀, hc₀, C₀, hC₀, href⟩ := h1
  let c := min c₀ 1 / 8
  have hc : 0 < c := div_pos (lt_min hc₀ zero_lt_one) (by norm_num)
  have hc₁ : 3 * c + c / 2 ≤ c₀ := by
    have hm : min c₀ 1 ≤ c₀ := min_le_left _ _
    dsimp [c]
    linarith
  have hc₂ : 4 * c ≤ 1 := by
    have hm : min c₀ 1 ≤ 1 := min_le_right _ _
    dsimp [c]
    linarith
  refine ⟨c, hc, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  obtain ⟨d, hd, hdeltaw⟩ := h3 r hr.1
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with κ hκ
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (c / 2) / d by positivity)] with δ hδ
  have hδd : δ * d ≤ c / 2 := (le_div_iff₀ hd).mp hδ.2
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
  filter_upwards [Ioc_mem_nhdsGT (lt_min hr.1 (show 0 < 2 * c₀ by positivity))] with r' hr'
  have hrate : r' ≤ r := hr'.2.trans (min_le_left _ _)
  have hrate₀ : r' / 2 ≤ c₀ := by linarith only [hr'.2.trans (min_le_right r (2 * c₀))]
  let E := convexExpMass (r' / 2)
  let B := C₀ + E + Λ * convexExpMass (r / 2)
  have hE : 0 < E := convexExpMass_pos (by linarith only [hr'.1])
  have hB : 0 < B := by
    dsimp [B]
    exact add_pos_of_pos_of_nonneg (add_pos hC₀ hE)
      (mul_nonneg hΛ (convexExpMass_pos (by linarith only [hr.1])).le)
  have hM : 0 < convexExpMass r' := convexExpMass_pos hr'.1
  let C := B * E + E ^ 2 + convexExpMass r' + B + 1
  have hBE : 0 ≤ B * E := mul_nonneg hB.le hE.le
  have hCB : B ≤ C := by dsimp [C]; linarith only [hBE, sq_nonneg E, hM]
  have hCE : E ^ 2 ≤ C := by dsimp [C]; linarith only [hBE, hB, hM]
  have hCBE : B * E ≤ C := by dsimp [C]; linarith only [sq_nonneg E, hB, hM]
  have hCM : convexExpMass r' ≤ C := by dsimp [C]; linarith only [hBE, sq_nonneg E, hB]
  refine ⟨C, hB.trans_le hCB, ?_⟩
  intro b _ hb hodd
  let hrefN := (href b hb hodd).1
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ' hΛ'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ς _hς
  let K : AdmConstants := ⟨r, r', κ * δ, δ, Λ, Λ', ς, θ⟩
  let Cb := ς ^ 2 + Λ' + 1
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  have htOne {t : ℝ} (ht : t ∈ Set.Ioc 0 θ) : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans hθ.2⟩
  have hcurv {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {m : ℕ} {ε : ℝ}
      (h : IsAdmissible K b m N ε H) (φ : TorusField N) (f : TorusField N) :
      -(c / 2) * (f ⬝ᵥ (-laplacian N *ᵥ f)) ≤ f ⬝ᵥ ((hessian H φ - hessian H 0) *ᵥ f) := by
    obtain ⟨w, hw, hD, _⟩ := h.2.2.2 φ
    exact curvature_lower hδ.1.le (mul_nonneg hκ.1.le hδ.1.le) hδd hdeltaw hw hD f
  refine ⟨Cb, hCb, ?_, ?_⟩
  · intro N _ hN m ε H h ν hν t ht a ha hbase φ
    change IsAdmissible K b m N ε H at h
    obtain ⟨_, _, _, hlow, _⟩ := hrefN N hN m ν hν t (htOne ht)
    obtain ⟨ν₀, t₀, hν₀, ht₀, hbase₀, _, _⟩ := h.2.2.1
    obtain ⟨_, _, _, _, _, hdecay, _⟩ := hrefN N hN m ν₀ hν₀ t₀ (htOne ht₀)
    obtain ⟨w, hw, ⟨_, hD⟩, _⟩ := h.2.2.2 φ
    have hexp (x y : TorusSite N) :
        |hessian H φ x y| ≤ B * Real.exp (-(r' / 2) * torusDist x y) := by
      let S := (refCov b m N ν₀ t₀)⁻¹
      let e := Real.exp (-(r' / 2) * torusDist x y)
      have hdxy : 0 ≤ torusDist x y := Real.sqrt_nonneg _
      have hentry : |S x y| ≤ C₀ * e := by
        have hdec := hdecay x y
        change |S x y| + _ + _ ≤ _ at hdec
        refine (le_trans ?_ hdec).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
        · exact le_add_of_nonneg_right (abs_nonneg _) |>.trans (le_add_of_nonneg_right (abs_nonneg _))
        · have hh := mul_le_mul_of_nonneg_right hrate₀ hdxy
          exact Real.exp_le_exp.mpr (by linarith only [hh])
      have hzero : |hessian H 0 x y - S x y| ≤ E * e := by
        refine (hbase₀ x y).trans ?_
        change ε * env r' 1 ![x, y] ≤ _
        have hbnd := convex_env_pair r' hr'.1 x y
        rw [show -r' * torusDist x y / 2 = -(r' / 2) * torusDist x y by ring] at hbnd
        exact (mul_le_of_le_one_left (convex_env_nonneg ..) h.1.2).trans hbnd
      have hchange : |hessian H φ x y - hessian H 0 x y| ≤ Λ * convexExpMass (r / 2) * e := by
        refine (hD x y).trans ?_
        change Λ * env r w ![x, y] ≤ _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hΛ
        refine (convex_env_le r ![x, y] (fun u => (hw u).2)).trans
          ((convex_env_pair r hr.1 x y).trans (mul_le_mul_of_nonneg_left ?_
            (convexExpMass_pos (div_pos hr.1 (by norm_num))).le))
        have hh := mul_le_mul_of_nonneg_right hrate hdxy
        exact Real.exp_le_exp.mpr (by linarith only [hh])
      change _ ≤ B * e
      calc
        _ = |(hessian H φ x y - hessian H 0 x y) + ((hessian H 0 x y - S x y) + S x y)| := by
          congr 1
          ring
        _ ≤ |hessian H φ x y - hessian H 0 x y| + (|hessian H 0 x y - S x y| + |S x y|) :=
          (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
        _ ≤ _ := by dsimp [B]; linarith only [hchange, hzero, hentry]
    obtain ⟨h₃, h₄, h₅, hg₃, hg₄, hg₅⟩ := convex_derivative_bounds h hr'.1 hΛ' φ
    refine ⟨?_, ?_, ?_, ?_, h₃, h₄, ?_, hg₃, hg₄, hg₅⟩
    · intro f
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hL := lap_form_nonneg f
      have hn : 0 ≤ f ⬝ᵥ f := sum_sq_eq_dot f ▸ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hstrong := lower_at_field h5 hr'.1 ha ht.1.le hCE hc.le hc₁ hlow hbase (hcurv h φ) f
      linarith only [hstrong, mul_nonneg (show 0 ≤ 2 * c by positivity)
        (add_nonneg hL (mul_nonneg ht.1.le hn))]
    · intro f
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact (le_abs_self _).trans ((schur_exp h5 _ (div_pos hr'.1 (by norm_num)) hB.le hexp f).trans
        (mul_le_mul_of_nonneg_right hCBE (sum_sq_eq_dot f ▸ (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
    · intro f
      have h := hcurv h φ f
      simpa only [Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, mul_neg, neg_mul, neg_neg] using h
    · intro x y
      rw [show -r' * torusDist x y / 2 = -(r' / 2) * torusDist x y by ring]
      exact (hexp x y).trans (mul_le_mul_of_nonneg_right hCB (Real.exp_nonneg _))
    · intro xs
      exact (h₅ xs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCM (by positivity)) (convex_env_nonneg ..))
  · intro N' _ hN' m ε H h ν hν t ht a ha hbase haSmall φ f
    change IsAdmissible K b m (b * N') ε H at h
    have hN : Even (b * N') := hN'.mul_left _
    obtain ⟨_, _, _, hlow, _⟩ := hrefN (b * N') hN m ν hν t (htOne ht)
    have hstrong := lower_at_field h5 hr'.1 ha ht.1.le hCE hc.le hc₁ hlow hbase (hcurv h φ) f
    have hp := h4 b N' hodd f
    rw [sum_sq_eq_dot] at hp
    let T := blockAvg b N'
    have hT : f ⬝ᵥ ((Tᵀ * T) *ᵥ f) = ∑ y, (T *ᵥ f) y ^ 2 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [dotProduct, pow_two]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    change _ ≤ f ⬝ᵥ (hessian H φ *ᵥ f) + f ⬝ᵥ ((Tᵀ * T) *ᵥ f)
    rw [hT]
    have hn : 0 ≤ f ⬝ᵥ f := sum_sq_eq_dot f ▸ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_right haSmall hn
    change _ ≤ _ + 2 * ∑ y, (T *ᵥ f) y ^ 2 at hp
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * c by positivity)
    have hT' : 0 ≤ (1 - 4 * c) * ∑ y, (T *ᵥ f) y ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hc₂) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ht' := mul_nonneg (show 0 ≤ 3 * c by positivity) (mul_nonneg ht.1.le hn)
    linarith only [hstrong, hh, hp', hT', ht']

end Phi44.Proofs
