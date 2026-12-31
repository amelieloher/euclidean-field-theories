module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Calculus
import SigmaModel.Proofs.Compact.Quartic.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The jet of the incoming remainder along the fine spins, for `GradTaylorJetsZero`

P2:L3115–3128.  The fine spins are functions of the parameters and only the spin of one site
`x` depends on a distinguished parameter.  By the formula of Faà di Bruno every term of the
jet has a derivative of the remainder at `x`, and the local bound `GradRemainderLocal` at that
site gives the powers of the chords seen from `x`.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact

/-- A jet of a composition with a map into a product, when only the component at `x` depends
on the parameter `l₀`: only derivatives of the outer map through the site `x` appear. -/
theorem comp_jet_bound {X : Type*} [Fintype X] [DecidableEq X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} (hj : j ≤ 3)
    (F : (X → E) → ℝ) (Q : (Fin j → ℝ) → X → E) (hF : ContDiffAt ℝ 3 F (Q 0))
    (hQ : ContDiffAt ℝ 3 Q 0) (x : X) (l₀ : Fin j)
    (hind : ∀ y, y ≠ x → ∀ᶠ t in 𝓝 0, Q t y = Q (Function.update t l₀ 0) y)
    (A φ : X → ℝ) (hφ : ∀ y, 0 ≤ φ y)
    (hA : ∀ y k, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k (fun t => Q t y) 0‖ ≤ A y)
    (T : ℝ) (hT : 0 ≤ T)
    (hD : ∀ m, 1 ≤ m → m ≤ j → ∀ ys : Fin m → X, (∃ b, ys b = x) → ∀ v : Fin m → E,
      (∀ b, ‖v b‖ ≤ 1) →
      |iteratedFDeriv ℝ m F (Q 0) (fun b => Pi.single (ys b) (v b))| ≤ T * ∏ b, φ (ys b))
    (Z : ℝ) (hZ1 : 1 ≤ Z) (hZ : ∑ y, φ y * A y ≤ Z) :
    |iteratedFDeriv ℝ j (fun t => F (Q t)) 0 (fun l => Pi.single l 1)| ≤
      Fintype.card (OrderedFinpartition j) * (T * Z ^ 3) := by
  have hcomp : iteratedFDeriv ℝ j (F ∘ Q) 0 =
      (ftaylorSeries ℝ F (Q 0)).taylorComp (ftaylorSeries ℝ Q 0) j :=
    iteratedFDeriv_comp (n := 3) hF hQ (by exact_mod_cast hj)
  have hA0 (y : X) : 0 ≤ A y :=
    (norm_nonneg _).trans (hA y 1 le_rfl (by have := l₀.isLt; omega))
  change |iteratedFDeriv ℝ j (F ∘ Q) 0 (fun l => Pi.single l 1)| ≤ _
  rw [hcomp, FormalMultilinearSeries.taylorComp, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  change |iteratedFDeriv ℝ c.length F (Q 0) (fun b =>
    iteratedFDeriv ℝ (c.partSize b) Q 0
      ((fun l => Pi.single l (1 : ℝ)) ∘ c.emb b))| ≤ _
  set w : Fin c.length → X → E := fun b =>
    iteratedFDeriv ℝ (c.partSize b) Q 0 ((fun l => Pi.single l (1 : ℝ)) ∘ c.emb b) with hw
  have hsize (b : Fin c.length) : c.partSize b ≤ j := c.partSize_le b
  have hproj (b : Fin c.length) (y : X) : w b y =
      iteratedFDeriv ℝ (c.partSize b) (fun t => Q t y) 0
        ((fun l => Pi.single l (1 : ℝ)) ∘ c.emb b) := by
    have hle : (c.partSize b : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (hsize b).trans hj
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => E) y).iteratedFDeriv_comp_left
      hQ hle
    change _ = iteratedFDeriv ℝ (c.partSize b)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => E) y ∘ Q) 0 _
    rw [h]
    rfl
  have hwA (b : Fin c.length) (y : X) : ‖w b y‖ ≤ A y := by
    rw [hproj]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_eq_one, mul_one]
    · exact hA y _ (c.partSize_pos b) (hsize b)
    · intro i _
      simp [Pi.norm_single]
  set b₀ := c.index l₀ with hb₀
  have hzero (y : X) (hy : y ≠ x) : w b₀ y = 0 := by
    rw [hproj]
    have hle : (c.partSize b₀ : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (hsize b₀).trans hj
    have hQy : ContDiffAt ℝ 3 (fun t => Q t y) 0 := contDiffAt_pi.mp hQ y
    refine deriv_eq_zero_of_indep l₀ (hQy.of_le hle) (hind y hy) _ (c.invEmbedding l₀) ?_
    exact congrArg (fun l => (Pi.single l (1 : ℝ) : Fin j → ℝ)) (c.emb_invEmbedding l₀)
  have hexp : (fun b => w b) = fun b => ∑ y, Pi.single y (w b y) :=
    funext fun b => (Finset.univ_sum_single (w b)).symm
  have hsum : iteratedFDeriv ℝ c.length F (Q 0) w =
      ∑ ys : Fin c.length → X,
        iteratedFDeriv ℝ c.length F (Q 0) (fun b => Pi.single (ys b) (w b (ys b))) := by
    conv_lhs => rw [show w = fun b => ∑ y, Pi.single y (w b y) from hexp]
    exact ContinuousMultilinearMap.map_sum _ _
  have hlen : c.length ≤ 3 := c.length_le.trans hj
  have hlen1 : 1 ≤ c.length := Nat.one_le_iff_ne_zero.mpr fun h => by
    have := b₀.isLt
    omega
  have hterm (ys : Fin c.length → X) :
      |iteratedFDeriv ℝ c.length F (Q 0) (fun b => Pi.single (ys b) (w b (ys b)))| ≤
        T * ∏ b, φ (ys b) * A (ys b) := by
    by_cases hx : ys b₀ = x
    swap
    · rw [ContinuousMultilinearMap.map_coord_zero _ b₀ (by rw [hzero _ hx, Pi.single_zero]),
        abs_zero]
      exact mul_nonneg hT (Finset.prod_nonneg fun b _ => mul_nonneg (hφ _) (hA0 _))
    set a : Fin c.length → ℝ := fun b => ‖w b (ys b)‖ with ha
    set v : Fin c.length → E := fun b => (a b)⁻¹ • w b (ys b) with hv
    have hav (b : Fin c.length) : Pi.single (ys b) (w b (ys b)) =
        a b • (Pi.single (ys b) (v b) : X → E) := by
      rw [← Pi.single_smul]
      congr 1
      by_cases h : w b (ys b) = 0
      · simp [hv, h]
      · simp only [hv]
        rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
    have hv1 (b : Fin c.length) : ‖v b‖ ≤ 1 := by
      simp only [hv, ha, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have hbound := hD c.length hlen1 c.length_le ys ⟨b₀, hx⟩ v hv1
    rw [show (fun b => Pi.single (ys b) (w b (ys b))) =
      fun b => a b • (Pi.single (ys b) (v b) : X → E) from funext hav,
      ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun b _ => norm_nonneg _)]
    calc (∏ b, a b) * |iteratedFDeriv ℝ c.length F (Q 0) (fun b => Pi.single (ys b) (v b))|
        ≤ (∏ b, A (ys b)) * (T * ∏ b, φ (ys b)) :=
          mul_le_mul (Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hwA b _)
            hbound (abs_nonneg _) (Finset.prod_nonneg fun b _ => hA0 _)
      _ = T * ∏ b, φ (ys b) * A (ys b) := by
          rw [Finset.prod_mul_distrib]
          ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ys _ => hterm ys).trans ?_)
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun _ : Fin c.length => fun y => φ y * A y),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ hT
  have h0 : 0 ≤ ∑ y, φ y * A y := Finset.sum_nonneg fun y _ => mul_nonneg (hφ _) (hA0 _)
  exact (pow_le_pow_left₀ h0 hZ _).trans (pow_le_pow_right₀ hZ1 hlen)

/-- The decay in the diameter of at most three sites, one of them `x`, is spread over the
sites. -/
theorem exp_diameter_le_prod {R m : ℕ} (hm : m ≤ 3) {r : ℝ} (hr : 0 ≤ r)
    (ys : Fin m → Site R R) (x : Site R R) (hx : ∃ b, ys b = x) :
    Real.exp (-(r / 8) * diameter ys) ≤ ∏ b, Real.exp (-(r / 24) * siteDist x (ys b)) := by
  obtain ⟨b₀, rfl⟩ := hx
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  have h : ∑ b, (siteDist (ys b₀) (ys b) : ℝ) ≤ 3 * diameter ys := by
    refine (Finset.sum_le_sum fun b _ => show (siteDist (ys b₀) (ys b) : ℝ) ≤ diameter ys by
      exact_mod_cast CompactQuartic.dist_le_diameter ys b₀ b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ r / 24 by positivity)
  linarith

/-- The jet of the incoming remainder along fine spins of which only the one at `x` depends on
the parameter `l₀`. -/
theorem remainder_jet (local_ : GradRemainderLocal.Stmt) {n : ℕ} (hn : 3 ≤ n)
    {r M M' : ℝ} (hr : 0 < r) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ b p : ℝ)
      (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      0 < τ → Pred.StepRegular τ r b (fun _ => M) M' p U K →
      ∀ q : Config (Site R R) n, q ∈ chart τ →
      ∀ (j : ℕ), j ≤ 3 → ∀ (Q : (Fin j → ℝ) → Site R R → Amb n),
      (∀ y, Q 0 y = (q y : Amb n)) → ContDiffAt ℝ 3 (normalizedExtension (remainder K U)) (Q 0) →
      ContDiffAt ℝ 3 Q 0 → ∀ (x : Site R R) (l₀ : Fin j),
      (∀ y, y ≠ x → ∀ᶠ t in 𝓝 0, Q t y = Q (Function.update t l₀ 0) y) →
      ∀ (A : Site R R → ℝ),
      (∀ y k, 1 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k (fun t => Q t y) 0‖ ≤ A y) →
      ∀ T : ℝ, 0 ≤ T → (∀ m, 1 ≤ m → m ≤ j →
        (∑ y, Real.exp (-(r / 8) * siteDist x y) * ‖(q y : Amb n) - q x‖) ^ (4 - m) ≤ T) →
      ∀ Z : ℝ, 1 ≤ Z → ∑ y, Real.exp (-(r / 24) * siteDist x y) * A y ≤ Z →
      |iteratedFDeriv ℝ j (fun t => normalizedExtension (remainder K U) (Q t)) 0
          (fun l => Pi.single l 1)| ≤ C * T * Z ^ 3 := by
  obtain ⟨C, hC, h⟩ := local_ n hn r M M' hr hM
  set N : ℕ := ∑ k ∈ Finset.range 4, Fintype.card (OrderedFinpartition k) with hN
  refine ⟨(N + 1) * C, by positivity, ?_⟩
  intro R _ τ b p U K hτ hreg q hq j hj Q hQ0 hF hQ x l₀ hind A hA T hT hS Z hZ1 hZ
  have hbound := comp_jet_bound hj (normalizedExtension (remainder K U)) Q hF hQ x l₀ hind A
    (fun y => Real.exp (-(r / 24) * siteDist x y)) (fun _ => Real.exp_nonneg _) hA
    (C * T) (mul_nonneg hC.le hT) (by
      intro m hm1 hmj ys hys v hv
      obtain ⟨b₀, hb₀⟩ := hys
      have h1 := h R τ b p U K hτ hreg q hq m hm1 (hmj.trans hj) ys v hv b₀
      rw [show Q 0 = fun y => (q y : Amb n) from funext hQ0]
      refine h1.trans ?_
      rw [hb₀]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hS m hm1 hmj) hC.le)
        (exp_diameter_le_prod (hmj.trans hj) hr.le ys x ⟨b₀, hb₀⟩) (Real.exp_nonneg _)
        (mul_nonneg hC.le hT))
    Z hZ1 hZ
  refine hbound.trans ?_
  have hcard : (Fintype.card (OrderedFinpartition j) : ℝ) ≤ N + 1 := by
    have : Fintype.card (OrderedFinpartition j) ≤ N :=
      Finset.single_le_sum (f := fun k => Fintype.card (OrderedFinpartition k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact_mod_cast this.trans (Nat.le_succ _)
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  ring

end SigmaModel.GradTaylorJetsZero
