module

public import Phi44.Proofs.S7b.Ord5.ConditionalPath
public import Phi44.Proofs.S7b.Ord5.ScalarBounds
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Ord5.CumulantLinear
import Phi44.Proofs.S7b.Ord5.EvenPath
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Interpolation

/-!
# The base contribution to the even fifth-order derivative

The change in the base cumulant along the quadratic interpolation
uses the degree cancellation of paper line 1513. The remaining
terms are compared by first-order interpolation.
-/

open Filter MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem changeAt (hparam : JointCumulant.DerivParameter.Stmt)
    {V : ℝ → TorusField (b * N) → ℝ} {G : TorusField (b * N) → ℝ}
    (hV : ∀ t, V t = fun x => V 0 x + t * G x)
    (hV₀ : ContDiff ℝ ∞ (V 0)) (hG : HasBoundedHigherDerivs G) {c : ℝ} (hc : 0 < c)
    (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hco : ∀ t ∈ Set.Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (V t) z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    {C : ℝ} (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ordFiveCumulant (V t) z' ys (Fin.cons G F)| ≤ C)
    (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) :
    |ordFiveCumulant (V τ) z' ys F - ordFiveCumulant (V 0) z' ys F| ≤ C := by
  let f (t : ℝ) := ordFiveCumulant (V (t * τ)) z' ys F
  let g (t : ℝ) := -ordFiveCumulant (V (t * τ)) z' ys (Fin.cons G F) * τ
  have hm (t : ℝ) (h : t ∈ Set.Icc 0 1) : t * τ ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg h.1 ht.1, (mul_le_of_le_one_left ht.1 h.2).trans ht.2⟩
  have hC := (abs_nonneg _).trans (hbound 0 ⟨le_rfl, zero_le_one⟩)
  have he := ordFive_interpolation (f := f) (g := g)
    (fun t hz => by
      have hd := ordFive_conditional_parameter hparam hV hV₀ hG hc z' ys (hco _ (hm t hz)) F hF
      simpa only [one_mul, f, g, Function.comp_def, id_eq] using hd.comp t ((hasDerivAt_id t).mul_const τ))
    (fun t hz => by
      dsimp only [g]
      rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right (hbound _ (hm t hz)) ht.1).trans
        (mul_le_of_le_one_right hC ht.2))
  simpa only [f, one_mul, zero_mul] using he

/-- After subtracting the leading Gaussian term, the even endpoint
difference is controlled by one pair and one triple error, the remaining
Gaussian base term, and the interpolation of the even increment. -/
public theorem ordFive_even_base_error
    (hparam : JointCumulant.DerivParameter.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (hexp : GibbsLaw.ExpMoments.Stmt)
    (V : ℝ → ℝ → TorusField (b * N) → ℝ) (D B E : TorusField (b * N) → ℝ)
    (hV : ∀ τ u z, V τ u z = V 0 0 z + u * D z + τ * (B z + u * E z))
    (hsm : ∀ τ u, ContDiff ℝ ∞ (V τ u))
    (hG : ∀ u, HasBoundedHigherDerivs (fun z => B z + u * E z))
    (hJ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasBoundedHigherDerivs (fun z => D z + τ * E z))
    (hD : HasBoundedHigherDerivs D) (hB : HasBoundedHigherDerivs B) (hE : HasBoundedHigherDerivs E)
    {c : ℝ} (hc : 0 < c) (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HessianGE c (conditionalPotential b (V τ u) z'))
    {r C d a q t A : ℝ} {w : TorusField (b * N)} {wbar : TorusField N}
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      OrdFiveScalarBound r C w wbar (V τ u) z' ys)
    (hDloc : IsLocalFactor (r / 16) 5 d w (fun z (_ : Fin 0 → TorusSite (b * N)) => D z))
    (hBloc : IsLocalFactor (r / 16) 5 t 1 (fun z (_ : Fin 0 → TorusSite (b * N)) => B z))
    (hEloc : IsLocalFactor (r / 16) 5 a w (fun z (_ : Fin 0 → TorusSite (b * N)) => E z))
    (hGloc : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsLocalFactor (r / 16) 5 q 1
      (fun z (_ : Fin 0 → TorusSite (b * N)) => B z + u * E z))
    (hzero : ordFiveCumulant (V 0 1) z' ys ![] = ordFiveCumulant (V 0 0) z' ys ![])
    (hquad : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |ordFiveCumulant (V 0 u) z' ys ![D, B]| ≤ A * envGrowth r wbar ys z') :
    |(-ordFiveCumulant (V 1 1) z' ys ![] + ordFiveCumulant (V 1 0) z' ys ![]) -
        ordFiveCumulant (V 0 1) z' ys ![E]| ≤
      (C * (q * d * t) + A + C * (a * t) + C * (q * a)) * envGrowth r wbar ys z' := by
  let W := envGrowth r wbar ys z'
  let P (τ u : ℝ) := conditionalPotential b (V τ u) z'
  let Ω (i : Fin 5) z := (blockAvg b N *ᵥ z) (ys i)
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hP (τ u : ℝ) (z : TorusField (b * N)) :
      P τ u z = P 0 0 z + u * D z + τ * (B z + u * E z) := by
    dsimp only [P, conditionalPotential]
    rw [hV τ u z]
    ring
  have hτ (τ u : ℝ) : V τ u = fun z => V 0 u z + τ * (B z + u * E z) := by
    funext z
    rw [hV τ u z, hV 0 u z, zero_mul, add_zero]
  have hu (τ u : ℝ) : V τ u = fun z => V τ 0 z + u * (D z + τ * E z) := by
    funext z
    rw [hV τ u z, hV τ 0 z]
    ring
  have hD₁ : IsLocalFactor (r / 16) 5 d (fun x => w x ^ (1 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => D z) := by simpa only [Real.rpow_one] using hDloc
  have hE₁ : IsLocalFactor (r / 16) 5 a (fun x => w x ^ (1 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => E z) := by simpa only [Real.rpow_one] using hEloc
  have hB₀ : IsLocalFactor (r / 16) 5 t (fun x => w x ^ (0 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => B z) := by
    simpa only [Real.rpow_zero, show (fun _ : TorusSite (b * N) => (1 : ℝ)) = (1 : TorusField (b * N)) from rfl] using hBloc
  have hG₀ (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
      IsLocalFactor (r / 16) 5 q (fun x => w x ^ (0 : ℝ))
        (fun z (_ : Fin 0 → TorusSite (b * N)) => B z + u * E z) := by
    simpa only [Real.rpow_zero, show (fun _ : TorusSite (b * N) => (1 : ℝ)) = (1 : TorusField (b * N)) from rfl]
      using hGloc u hu'
  have FB : ∀ i : Fin 1, HasExpGrowth (![B] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ ordFive_hasExpGrowth hB
  have FDB : ∀ i : Fin 2, HasExpGrowth (![D, B] i) := by
    intro i
    fin_cases i
    · exact ordFive_hasExpGrowth hD
    · exact ordFive_hasExpGrowth hB
  have hDB (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
      |ordFiveCumulant (V τ u) z' ys ![D, B]| ≤ (C * (q * d * t) + A) * W := by
    have hcng := changeAt hparam (fun a => hτ a u) (hsm 0 u) (hG u) hc z' ys
      (fun a ha => hco a ha u hu') ![D, B] FDB (C := C * (q * d * t) * W)
      (fun a ha => by
        rw [show Fin.cons (fun z => B z + u * E z) ![D, B] = ![(fun z => B z + u * E z), D, B]
          from by funext i; fin_cases i <;> rfl]
        simpa only [W, zero_add, add_zero, Real.rpow_one] using
          ordFive_bound_triple (hW a ha u hu') (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
            (by norm_num : (0 : ℝ) + 1 + 0 ≤ 1) (hG₀ u hu') hD₁ hB₀)
      τ ht
    let x := ordFiveCumulant (V τ u) z' ys ![D, B]
    let y := ordFiveCumulant (V 0 u) z' ys ![D, B]
    change |x| ≤ _
    rw [← sub_add_cancel x y, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hcng (hquad u hu'))
  have hbase (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) :
      |ordFiveCumulant (V τ 1) z' ys ![B] - ordFiveCumulant (V τ 0) z' ys ![B]| ≤
        (C * (q * d * t) + A + C * (a * t)) * W := by
    apply ordFive_conditional_change hparam (hu τ) (hsm τ 0) (hJ τ ht) hc z' ys
      (fun u hu' => hco τ ht u hu') ![B] FB
    intro u hu'
    obtain ⟨hdens, _, hm⟩ := hexp (TorusSite (b * N)) (P τ u) c hc
      (((ordFive_potential_hessian (hsm τ u) z').1).of_le (by simp)) (hco τ ht u hu')
    have hlin' := ordFive_cumulant_affine (V := V τ u) (z' := z') (ys := ys) hlin hdens.isProbabilityMeasure
      hm ![B] FB (ordFive_hasExpGrowth hE) (ordFive_hasExpGrowth hD) τ
    have he (F : TorusField (b * N) → ℝ) : Fin.cons F ![B] = ![F, B] := by
      funext i
      fin_cases i <;> rfl
    simp only [he, add_comm (τ * E _) (D _)] at hlin'
    rw [he, hlin']
    have hEB : |ordFiveCumulant (V τ u) z' ys ![E, B]| ≤ C * (a * t) * W := by
      simpa only [W, add_zero, Real.rpow_one] using
        ordFive_bound_pair (hW τ ht u hu') (Or.inr (Or.inr rfl)) (Or.inl rfl)
          (by norm_num : (1 : ℝ) + 0 ≤ 1) hE₁ hB₀
    rw [add_mul, add_comm ((C * (q * d * t) + A) * W)]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hEB)
      (hDB τ ht u hu'))
  have herror (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) :
      |ordFiveCumulant (V τ 1) z' ys ![(fun z => B z + 1 * E z), E]| ≤ C * (q * a) * W := by
    simpa only [W, zero_add, Real.rpow_one] using
      ordFive_bound_pair (hW τ ht 1 I₁) (Or.inl rfl) (Or.inr (Or.inr rfl))
        (by norm_num : (0 : ℝ) + 1 ≤ 1) (hG₀ 1 I₁) hE₁
  rw [add_mul]
  have he := ordFive_even_path hparam hlin hexp (P 0 0) D B E P hP
    (fun τ u => (ordFive_potential_hessian (hsm τ u) z').1) hG hE hB hc hco
    (by decide : 1 ≤ 5) Ω (fun i => ordFive_observation_growth (b := b) (ys i))
  have happ (G : TorusField (b * N) → ℝ) : Fin.append ![G] Ω = Fin.cons G Ω := by
    funext i
    fin_cases i <;> rfl
  have happ₂ (G H : TorusField (b * N) → ℝ) : Fin.append ![G, H] Ω = Fin.cons G (Fin.cons H Ω) := by
    funext i
    fin_cases i <;> rfl
  have hempty : Fin.append ![] Ω = Ω := by funext i; fin_cases i <;> rfl
  have hz : jointCumulant (gibbsLaw (P 0 1)) Ω = jointCumulant (gibbsLaw (P 0 0)) Ω := by
    change jointCumulant (conditionalLaw b (V 0 1) z') Ω = jointCumulant (conditionalLaw b (V 0 0) z') Ω
    rw [← hempty]
    exact hzero
  have hb (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) :
      |jointCumulant (gibbsLaw (P τ 1)) (Fin.cons B Ω) - jointCumulant (gibbsLaw (P τ 0)) (Fin.cons B Ω)| ≤
        (C * (q * d * t) + A + C * (a * t)) * W := by
    rw [← happ]
    exact hbase τ ht
  have hf (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) :
      |jointCumulant (gibbsLaw (P τ 1)) (Fin.cons (fun z => B z + E z) (Fin.cons E Ω))| ≤ C * (q * a) * W := by
    rw [← happ₂]
    change |ordFiveCumulant (V τ 1) z' ys ![(fun z => B z + E z), E]| ≤ _
    simpa only [one_mul] using herror τ ht
  have h := he hz hb hf
  unfold ordFiveCumulant
  rw [hempty, happ]
  exact h

end Phi44.Proofs
