module

public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.WeightedLaplacianBound
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Coercive.Columns
import Phi44.Proofs.S7.Coercive.Kernels
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! # Lemma 7.6, coercivity with a multiplier (paper lines 964–1013). -/

open Finset Matrix Real Filter
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem perturb_form (hSchur : SchurTest.Stmt) {N : ℕ} [NeZero N]
    {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (S R : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hS : ∀ x y, |S x y - R x y| ≤ ε * env r 1 ![x, y]) (f : TorusField N) :
    coerciveQ R f - ε * coerciveExpMass (r / 2) ^ 2 * ∑ x, f x ^ 2 ≤ coerciveQ S f := by
  let K := ε * coerciveExpMass (r / 2) ^ 2
  have hK : 0 ≤ K := mul_nonneg hε (sq_nonneg _)
  have he (x y : TorusSite N) : |(S - R) x y| ≤
      (ε * coerciveExpMass (r / 2)) * exp (-(r / 2) * torusDist x y) := by
    rw [Matrix.sub_apply, mul_assoc]
    exact (hS x y).trans (mul_le_mul_of_nonneg_left (coercive_env_one_le hr x y) hε)
  have hm (x : TorusSite N) :
      ∑ y, (ε * coerciveExpMass (r / 2)) * exp (-(r / 2) * torusDist x y) ≤ K := by
    rw [← mul_sum, show K = (ε * coerciveExpMass (r / 2)) * coerciveExpMass (r / 2) by dsimp [K]; ring]
    exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ (by positivity) x)
      (mul_nonneg hε (coerciveExpMass_pos (by positivity)).le)
  have hrow (x : TorusSite N) : ∑ y, |(S - R) x y| * 1 ≤ K * 1 := by
    simp only [mul_one]
    exact (sum_le_sum fun y _ => he x y).trans (hm x)
  have hcol (y : TorusSite N) : ∑ x, |(S - R) x y| * 1 ≤ K * 1 := by
    simp only [mul_one]
    exact (sum_le_sum fun x _ => by rw [torusDist_comm y x]; exact he x y).trans (hm y)
  have h := hSchur (TorusSite N) (TorusSite N) (S - R) (fun _ => 1) (fun _ => 1) K K
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) hrow hcol f f
  change |coerciveQ (S - R) f| ≤ _ at h
  rw [coercive_qsub, ← pow_two K, sqrt_sq hK, mul_assoc, ← pow_two, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h
  linarith only [(abs_le.mp h).1]

private theorem conjugated_lower (hconj : ConjugationIdentity.Stmt) {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.IsSymm) (φ f : TorusField N)
    (E : ℝ) (hE : ∑ x, f x ^ 2 * ∑ y, |A x y| * (cosh (φ x - φ y) - 1) ≤ E) :
    coerciveQ A f - E ≤
      (fun x => exp (φ x) * f x) ⬝ᵥ (A *ᵥ fun x => exp (-φ x) * f x) := by
  obtain ⟨he, hl⟩ := hconj (TorusSite N) A φ f hA
  rw [he]
  change -_ ≤ _ at hl
  change coerciveQ A f - E ≤ coerciveQ A f + _
  linarith only [hE, hl]

private theorem sum_reference_row {N b : ℕ} [NeZero N] (f : TorusField N) (o : TorusSite N)
    (c s K ε P : ℝ) :
    (∑ x, f x ^ 2 * (K * ((c / b) ^ 2 + s ^ 2 / (1 + torusDist x o) ^ 2) + ε * P)) =
      K * (c ^ 2 * coerciveMass b f + s ^ 2 * coerciveHardy o f) +
      ε * P * ∑ x, f x ^ 2 := by
  simp only [coerciveMass, coerciveHardy, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [div_pow, div_eq_mul_inv]; ring

private theorem curvature_lower {N : ℕ} [NeZero N] {γ δ r Λ L : ℝ} (hδ : 0 ≤ δ)
    (D : Matrix (TorusSite N) (TorusSite N) ℝ) (w f : TorusField N)
    (hD : CurvatureBounds γ δ Λ r D w)
    (hL : -coerciveQ (weightedLaplacian r w) f ≤ L * coerciveQ (-laplacian N) f) :
    (1 / 2) * coerciveQ (D - δ • weightedLaplacian r w) f +
      γ / 2 * coerciveQ (diagonal w) f - δ * L * coerciveQ (-laplacian N) f ≤ coerciveQ D f := by
  have hd := hD.1 f
  change coerciveQ _ f ≤ coerciveQ D f at hd
  rw [coercive_qadd, coercive_qsmul, coercive_qsmul] at hd
  rw [coercive_qsub, coercive_qsmul]
  have h := mul_le_mul_of_nonneg_left hL hδ
  linarith only [hd, h]

private theorem free_lower {b n : ℕ} [NeZero b] [NeZero n] {a r : ℝ}
    (hP : BlockPoincare.Stmt) (hb : Odd b) (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 8) (haR : 8 * a ≤ r)
    (f : TorusField (b * n)) :
    2 * a * coerciveEnergy b f + a * coerciveQ (-laplacian (b * n)) f ≤
      r * coerciveQ (-laplacian (b * n)) f + (1 / 2) * ∑ y, (blockAvg b n *ᵥ f) y ^ 2 := by
  have hp := mul_le_mul_of_nonneg_left (hP b n hb f) (show 0 ≤ 2 * a by positivity)
  have he := mul_le_mul_of_nonneg_right haR (coercive_laplacian_nonneg f)
  have hn := coercive_laplacian_nonneg f
  have hT := mul_le_mul_of_nonneg_right (show 4 * a ≤ 1 / 2 by linarith only [ha₁])
    (show 0 ≤ ∑ y, (blockAvg b n *ᵥ f) y ^ 2 from sum_nonneg fun y _ => sq_nonneg _)
  rw [coercive_energy_eq, coerciveMass]
  change 2 * a * coerciveMass b f ≤ 2 * a *
    (coerciveQ (-laplacian (b * n)) f + 2 * ∑ y, (blockAvg b n *ᵥ f) y ^ 2) at hp
  dsimp only [coerciveMass] at hp
  have h5 : 5 * a * coerciveQ (-laplacian (b * n)) f ≤
      8 * a * coerciveQ (-laplacian (b * n)) f :=
    mul_le_mul_of_nonneg_right (by linarith only [ha]) hn
  linarith only [hp, he, hT, h5]

private theorem bounded_near_zero {u : ℝ} (hu : 0 < u) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ≤ u :=
  (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 u from Ioo_mem_nhdsGT hu).mono fun _ hx => ⟨hx.1, hx.2.le⟩

private theorem exp_split {N : ℕ} (f ρ φ : TorusField N)
    (h : ∀ x, ρ x = exp (φ x)) :
    (fun x => ρ x * f x) = (fun x => exp (φ x) * f x) ∧
    (fun x => f x / ρ x) = (fun x => exp (-φ x) * f x) := by
  constructor
  · funext x
    rw [h]
  · funext x
    rw [h, exp_neg, div_eq_mul_inv, mul_comm]

public theorem coercivityWithMultiplier_of (h1 : Phi44.GaussianReference.Stmt)
    (h2 : Phi44.GaussianReference.inequalities.Stmt) (_h3 : Phi44.BoundsAtEveryField.Stmt)
    (h4 : Phi44.BoundsAtEveryField.deltaw.Stmt) (h5 : Phi44.BlockPoincare.Stmt)
    (h6 : Phi44.SchurTest.Stmt) (h7 : Phi44.ConjugationIdentity.Stmt)
    (_h8 : Phi44.TorusSobolevHardy.Stmt) : Phi44.CoercivityWithMultiplier.Stmt := by
  obtain ⟨r₀, hr₀, M₀, hM₀, href⟩ := h1
  obtain ⟨H, hH, hSob⟩ := h2.2
  let a := min r₀ 1 / 8
  let B₀ := 16 * exp 1 ^ 2
  let K := M₀ * coerciveReferenceCost r₀
  let U := (K + B₀) * (1 + H)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have haR : 8 * a ≤ r₀ := by dsimp [a]; linarith only [min_le_left r₀ (1 : ℝ)]
  have hK : 0 < K := mul_pos hM₀ (coerciveReferenceCost_pos hr₀)
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  -- Fix the output constants before the multiplier and admissibility parameters.
  classical
  refine ⟨a, ha, coerciveColumnConst a H, coerciveColumnConst_pos ha hH, ?_⟩
  filter_upwards [bounded_near_zero (show 0 < min 1 (a / (8 * U)) by positivity)] with c₀ hc₀
  have hc₁ : c₀ ≤ 1 := hc₀.2.trans (min_le_left ..)
  have hcsmall : U * c₀ ^ 2 ≤ a / 8 := by
    have hc := (le_div_iff₀ (show 0 < 8 * U by positivity)).mp (hc₀.2.trans (min_le_right ..))
    have hsq : c₀ ^ 2 ≤ c₀ := by nlinarith only [mul_le_of_le_one_left hc₀.1.le hc₁]
    linarith only [hc, mul_le_mul_of_nonneg_left hsq hU.le]
  filter_upwards [bounded_near_zero zero_lt_one] with r hr
  obtain ⟨L, hL, hLap⟩ := h4 r hr.1
  obtain ⟨L', hL', hLap'⟩ := h4 (r / 4) (div_pos hr.1 (by norm_num))
  filter_upwards [bounded_near_zero zero_lt_one] with κ hκ
  filter_upwards [bounded_near_zero (div_pos ha hL)] with δ hδ
  have hδL : δ * L ≤ a := (le_div_iff₀ hL).mp hδ.2
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
  let V := Λ * coerciveReferenceCost r
  let W := coerciveExpMass (r / 4)
  have hV : 0 < V := mul_pos (zero_lt_one.trans_le hΛ) (coerciveReferenceCost_pos hr.1)
  have hW : 0 < W := coerciveExpMass_pos (div_pos hr.1 (by norm_num))
  filter_upwards [bounded_near_zero (show 0 < min (1 / 2) (min (a / (8 * U)) (a / (4 * V * W * H))) by positivity)] with ζ hζ
  have hζ₁ : ζ ≤ 1 / 2 := hζ.2.trans (min_le_left ..)
  have hζU : U * ζ ^ 2 ≤ a / 8 := by
    have hz := (le_div_iff₀ (show 0 < 8 * U by positivity)).mp
      ((hζ.2.trans (min_le_right ..)).trans (min_le_left ..))
    have hsq : ζ ^ 2 ≤ ζ := by nlinarith only [mul_le_of_le_one_left hζ.1.le (show ζ ≤ 1 by linarith only [hζ₁])]
    linarith only [hz, mul_le_mul_of_nonneg_left hsq hU.le]
  have hζV : V * W * H * ζ ^ 2 ≤ a / 4 := by
    have hz := (le_div_iff₀ (show 0 < 4 * V * W * H by positivity)).mp
      ((hζ.2.trans (min_le_right ..)).trans (min_le_right ..))
    have hsq : ζ ^ 2 ≤ ζ := by nlinarith only [mul_le_of_le_one_left hζ.1.le (show ζ ≤ 1 by linarith only [hζ₁])]
    linarith only [hz, mul_le_mul_of_nonneg_left hsq (show 0 ≤ V * W * H by positivity)]
  -- The block size absorbs the exponential slope and the weighted curvature cost.
  intro r' hr'
  have hg : 0 < κ * δ := mul_pos hκ.1 hδ.1
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge
    (max (3 : ℝ) (max (4 / r₀) (max (4 / r') (max (4 / r) (max (8 * V * L' / a) (4 * V * W / (κ * δ)))))))
  filter_upwards [eventually_ge_atTop b₀] with b hb
  have hbR := hb₀.trans (Nat.cast_le.mpr hb)
  have hb3 : (3 : ℝ) ≤ b := (le_max_left ..).trans hbR
  have hb3n : 3 ≤ b := by exact_mod_cast hb3
  have hb1n : 1 ≤ b := by omega
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1n
  have hb' : (0 : ℝ) < b := zero_lt_one.trans_le hb1
  have hcb (q : ℝ) (hq : 0 < q) (hbq : 4 / q ≤ (b : ℝ)) : c₀ / b ≤ q / 4 := by
    have h := (div_le_iff₀ hq).mp hbq
    exact (div_le_iff₀ hb').mpr (by linarith only [h, hc₁])
  have hbR' := (le_max_right ..).trans hbR
  have hcRef := hcb r₀ hr₀ ((le_max_left ..).trans hbR')
  have hbR'' := (le_max_right ..).trans hbR'
  have hcPert := hcb r' hr'.1 ((le_max_left ..).trans hbR'')
  have hbR''' := (le_max_right ..).trans hbR''
  have hcD := hcb r hr.1 ((le_max_left ..).trans hbR''')
  have hbD := (le_max_right ..).trans hbR'''
  have hcbsq : (c₀ / b) ^ 2 ≤ (b : ℝ)⁻¹ := by
    have h : 0 ≤ c₀ / b := div_nonneg hc₀.1.le hb'.le
    have hu : c₀ / b ≤ 1 := (div_le_iff₀ hb').mpr (by linarith only [hb1, hc₁])
    refine (show (c₀ / b) ^ 2 ≤ c₀ / b by nlinarith only [mul_le_of_le_one_left h hu]).trans ?_
    simpa only [one_div] using div_le_div_of_nonneg_right hc₁ hb'.le
  have hDb : V * (c₀ / b) ^ 2 * (2 * L') ≤ a / 4 := by
    have h := (div_le_iff₀ ha).mp (show 8 * V * L' / a ≤ (b : ℝ) from (le_max_left ..).trans hbD)
    have h' : (2 * V * L') * (b : ℝ)⁻¹ ≤ a / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hb']
      linarith only [h]
    linarith only [h', mul_le_mul_of_nonneg_left hcbsq (show 0 ≤ 2 * V * L' by positivity)]
  have hDw : V * (c₀ / b) ^ 2 * (2 * W) ≤ κ * δ / 2 := by
    have h := (div_le_iff₀ hg).mp (show 4 * V * W / (κ * δ) ≤ (b : ℝ) from (le_max_right ..).trans hbD)
    have h' : (2 * V * W) * (b : ℝ)⁻¹ ≤ κ * δ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hb']
      linarith only [h]
    linarith only [h', mul_le_mul_of_nonneg_left hcbsq (show 0 ≤ 2 * V * W by positivity)]
  let P := coerciveExpMass (r' / 2) ^ 2
  let J := coercivePerturbCost b r'
  have hP : 0 < P := pow_pos (coerciveExpMass_pos (div_pos hr'.1 (by norm_num))) _
  have hJ : 0 < J := coercivePerturbCost_pos b hr'.1
  filter_upwards [bounded_near_zero (show 0 < a * ((b : ℝ) ^ 2)⁻¹ / (4 * (P + J)) by positivity)] with ε hε
  have hεsmall : ε * (P + J) ≤ (a / 4) * ((b : ℝ) ^ 2)⁻¹ := by
    have h := (le_div_iff₀ (show 0 < 4 * (P + J) by positivity)).mp hε.2
    linarith only [h]
  intro ib hbOdd n in' hn m ν hν t ht S hSym _hConv hS D w hDS hw hD
  have hbN : b ≤ b * n := by
    simpa only [mul_one] using Nat.mul_le_mul_left b (show 1 ≤ n from NeZero.pos n)
  have hSH (f : TorusField (b * n)) (o : TorusSite (b * n)) :
      sqrt (∑ x, f x ^ 4) + coerciveHardy o f ≤ H * coerciveEnergy b f :=
    hSob b hb1n (b * n) hbN o f
  let R := (refCov b m (b * n) ν t)⁻¹
  have hRef := (href b hb3n hbOdd).1 (b * n) (hn.mul_left b) m ν hν t ht
  have hRF (f : TorusField (b * n)) : r₀ * coerciveQ (-laplacian (b * n)) f ≤ coerciveQ R f := by
    have h := hRef.2.2.2.1 f
    change coerciveQ _ f ≤ coerciveQ R f at h
    rw [coercive_qsmul, coercive_qadd, coercive_qsmul, coercive_qone] at h
    have ht' : 0 ≤ r₀ * (t * ∑ x, f x ^ 2) := mul_nonneg hr₀.le
      (mul_nonneg ht.1.le (sum_nonneg fun _ _ => sq_nonneg _))
    linarith only [h, ht']
  have hRE (x y : TorusSite (b * n)) : |R x y| ≤ M₀ * exp (-r₀ * torusDist x y) := by
    have h := hRef.2.2.2.2.2.1 x y
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans h)
  have hfirst (ρ : TorusField (b * n)) (hρ : IsMultiplier b c₀ ζ ρ) (f : TorusField (b * n)) :
      a * coerciveEnergy b f + (1 / 2) * coerciveQ (D - δ • weightedLaplacian r w) f ≤
        (fun x => ρ x * f x) ⬝ᵥ ((S + (blockAvg b n)ᵀ * blockAvg b n + D) *ᵥ fun x => f x / ρ x) := by
    obtain ⟨ψ, s, o, hψ, hs, hsζ, hρ⟩ := hρ
    let φ := coerciveExponent b o ψ s
    have hs₁ := hsζ.trans hζ₁
    have hs₁' : s ≤ 1 := by linarith only [hs₁]
    have hs_sq : s ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ hs hsζ 2
    have ⟨he, he'⟩ := exp_split f ρ φ
      (fun x => (hρ x).trans (coercive_exp_eq b o ψ s x).symm)
    rw [he, he', add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
    let E := coerciveEnergy b f
    let m₂ := coerciveMass b f
    let G := coerciveQ (-laplacian (b * n)) f
    let Wf := coerciveQ (diagonal w) f
    let Fh := coerciveHardy o f
    have hG := coercive_laplacian_nonneg f
    have hm₂ := coercive_mass_nonneg b f
    have hFh := coercive_hardy_nonneg o f
    have hWf : 0 ≤ Wf := by
      rw [show Wf = _ from coercive_qdiag w f]
      exact sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _)
    have hE := coercive_energy_eq b f
    have hmass : m₂ ≤ E := by rw [show E = G + m₂ from hE]; exact le_add_of_nonneg_left hG
    have hgrad : G ≤ E := by rw [show E = G + m₂ from hE]; exact le_add_of_nonneg_right hm₂
    have hhardy : Fh ≤ H * E := (le_add_of_nonneg_left (sqrt_nonneg _)).trans (hSH f o)
    -- Lines 925–929 give the lower bound before conjugation.
    have hsz := perturb_form h6 hr'.1 hε.1.le S R hS f
    have hcr := curvature_lower hδ.1.le D w f hD (hLap _ w f hw)
    have hbase := free_lower h5 hbOdd ha.le ha₁ haR f
    -- Lines 930–945 treat the reference, curvature and observation contributions.
    have hsL := conjugated_lower h7 S hSym φ f
      (K * (c₀ ^ 2 * m₂ + s ^ 2 * Fh) + ε * J * ∑ x, f x ^ 2) (by
        rw [← sum_reference_row f o c₀ s K ε J]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (coercive_reference_row (NeZero.pos b) hr₀ hr'.1 hcRef hcPert hs hs₁' hε.1.le hM₀.le o ψ hψ S R hRE hS x)
          (sq_nonneg _))
    have hDconj := conjugated_lower h7 D hDS φ f
      (V * ((c₀ / b) ^ 2 * (2 * W * Wf + 2 * L' * G) + s ^ 2 * W * Fh))
      (coercive_curvature_cost (NeZero.pos b) hr.1 hcD hs hs₁' (zero_le_one.trans hΛ)
        o ψ hψ (fun g => hLap' _ 1 g (fun _ => ⟨zero_le_one, le_rfl⟩)) D w hw hD.2 f)
    have hblock := coercive_block_lower (n := n) hbOdd hc₀.1.le hc₁ hs hs₁ o ψ hψ f
    -- Spend the screened-energy allowance and the positive diagonal weight.
    have herr₁ : K * (c₀ ^ 2 * m₂ + s ^ 2 * Fh) + B₀ * (c₀ ^ 2 + s ^ 2) * (m₂ + Fh) ≤
        (a / 4) * E := by
      have hh : c₀ ^ 2 * m₂ + s ^ 2 * Fh ≤ (c₀ ^ 2 + s ^ 2) * (m₂ + Fh) := by
        nlinarith only [mul_nonneg (sq_nonneg c₀) hFh, mul_nonneg (sq_nonneg s) hm₂]
      have hbudget : U * (c₀ ^ 2 + s ^ 2) ≤ a / 4 := by
        linarith only [hcsmall, hζU, mul_le_mul_of_nonneg_left hs_sq hU.le]
      calc
        _ ≤ (K + B₀) * (c₀ ^ 2 + s ^ 2) * (m₂ + Fh) := by
          linarith only [mul_le_mul_of_nonneg_left hh hK.le]
        _ ≤ (K + B₀) * (c₀ ^ 2 + s ^ 2) * (E + H * E) :=
          mul_le_mul_of_nonneg_left (add_le_add hmass hhardy) (by positivity)
        _ = (U * (c₀ ^ 2 + s ^ 2)) * E := by dsimp only [U]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (coercive_energy_nonneg b f)
    have herr₂ : V * ((c₀ / b) ^ 2 * (2 * W * Wf + 2 * L' * G) + s ^ 2 * W * Fh) ≤
        (κ * δ / 2) * Wf + (a / 2) * E := by
      have hA := mul_le_mul_of_nonneg_right hDw hWf
      have hB := mul_le_mul_of_nonneg_right hDb hG
      have hC := mul_le_mul_of_nonneg_left hhardy (show 0 ≤ V * s ^ 2 * W by positivity)
      have hd : V * W * H * s ^ 2 ≤ a / 4 :=
        (mul_le_mul_of_nonneg_left hs_sq (by positivity)).trans hζV
      have hD' := mul_le_mul_of_nonneg_right hd (coercive_energy_nonneg b f)
      have hEg := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ a / 4 by positivity)
      linarith only [hA, hB, hC, hD', hEg]
    have herr₃ : ε * P * (∑ x, f x ^ 2) + ε * J * (∑ x, f x ^ 2) ≤ (a / 4) * E := by
      have h := mul_le_mul_of_nonneg_right hεsmall (show 0 ≤ ∑ x, f x ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
      have h' := mul_le_mul_of_nonneg_left hmass (show 0 ≤ a / 4 by positivity)
      change (a / 4) * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) ≤ (a / 4) * E at h'
      linarith only [h, h']
    have hδG := mul_le_mul_of_nonneg_right hδL hG
    change a * E + _ ≤ _
    change _ - ε * P * (∑ x, f x ^ 2) ≤ _ at hsz
    change _ - δ * L * G ≤ _ at hcr
    change 2 * a * E + a * G ≤ _ at hbase
    have hextra := hRF f
    change r₀ * G ≤ _ at hextra
    linarith only [hbase, hextra, hsz, hcr, hsL, hDconj, hblock, herr₁, herr₂, herr₃, hδG]
  refine ⟨hfirst, coercive_columns hbOdd ha hc₀.1.le hc₁ hζ.1.le (by linarith only [hζ₁]) hH hSH S D ?_⟩
  intro ρ hρ f
  have hd := hD.1 f
  change coerciveQ _ f ≤ coerciveQ D f at hd
  rw [coercive_qadd, coercive_qsmul, coercive_qsmul] at hd
  have hdiag : 0 ≤ coerciveQ (diagonal w) f := by
    rw [coercive_qdiag]
    exact sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _)
  have hnon : 0 ≤ coerciveQ (D - δ • weightedLaplacian r w) f := by
    rw [coercive_qsub, coercive_qsmul]
    linarith only [hd, mul_nonneg hg.le hdiag]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (1 / 2) * coerciveQ (D - δ • weightedLaplacian r w) f)).trans
    (hfirst ρ hρ f)

end Phi44.Proofs
