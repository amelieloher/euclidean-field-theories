module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The closed graph energy is the supremum of penalised graph minima (L4836–L4840). -/

public section

open scoped ENNReal Topology
open Set Filter

namespace SigmaModel.CostExteriorTwo

variable {𝕜 H E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A norm bound on arbitrarily accurate approximations in a closed linear subspace yields
an exact preimage with the same bound. -/
theorem exists_preimage_of_approx (G : Submodule 𝕜 H) (hG : IsClosed (G : Set H))
    (L : H →L[𝕜] E) (v : E) (C : ℝ)
    (h : ∀ k : ℕ, ∃ x ∈ G, ‖x‖ ^ 2 ≤ C ∧ ‖L x - v‖ ≤ 1 / (k + 1 : ℝ)) :
    ∃ x ∈ G, L x = v ∧ ‖x‖ ^ 2 ≤ C := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  let := InnerProductSpace.rclikeToReal 𝕜 E
  let K (k : ℕ) : Set H := {x | x ∈ G ∧ ‖L x - v‖ ≤ 1 / (k + 1 : ℝ)}
  have hK (k : ℕ) : IsClosed (K k) :=
    hG.inter (isClosed_le (L.continuous.sub continuous_const).norm continuous_const)
  have hKn (k : ℕ) : (K k).Nonempty := by
    obtain ⟨x, hx, -, hdist⟩ := h k
    exact ⟨x, hx, hdist⟩
  have hKc (k : ℕ) : Convex ℝ (K k) := by
    have he : K k = (G : Set H) ∩ L ⁻¹' Metric.closedBall v (1 / (k + 1 : ℝ)) := by
      ext x
      simp [K, dist_eq_norm]
    rw [he]
    exact (G.restrictScalars ℝ).convex.inter
      ((convex_closedBall _ _).linear_preimage (L.restrictScalars ℝ).toLinearMap)
  choose x hx using fun k : ℕ =>
    exists_norm_eq_iInf_of_complete_convex (hKn k) (hK k).isComplete (hKc k) (0 : H)
  have hmin (k : ℕ) (y : H) (hy : y ∈ K k) : ‖x k‖ ≤ ‖y‖ := by
    have he := (hx k).2
    rw [zero_sub, norm_neg] at he
    rw [he]
    have hb : BddBelow (range fun z : K k => ‖(0 : H) - (z : H)‖) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    simpa using ciInf_le hb ⟨y, hy⟩
  have hnest {i j : ℕ} (hij : i ≤ j) : K j ⊆ K i := by
    intro y hy
    refine ⟨hy.1, hy.2.trans ?_⟩
    gcongr
  have hmono : Monotone fun k => ‖x k‖ := fun i j hij =>
    hmin i _ (hnest hij (hx j).1)
  have hb (k : ℕ) : ‖x k‖ ^ 2 ≤ C := by
    obtain ⟨y, hy, hyC, hyd⟩ := h k
    exact (pow_le_pow_left₀ (norm_nonneg _) (hmin k y ⟨hy, hyd⟩) 2).trans hyC
  have hbb : BddAbove (range fun k => ‖x k‖) :=
    ⟨Real.sqrt C, by rintro _ ⟨k, rfl⟩; exact Real.le_sqrt_of_sq_le (hb k)⟩
  let b := ⨆ k, ‖x k‖
  have ht : Tendsto (fun k => ‖x k‖) atTop (𝓝 b) :=
    tendsto_atTop_ciSup hmono hbb
  have hnear (i j : ℕ) (hij : i ≤ j) :
      ‖x i - x j‖ ^ 2 ≤ 2 * (‖x j‖ ^ 2 - ‖x i‖ ^ 2) := by
    have hm := (hKc i) (hx i).1 (hnest hij (hx j).1)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hmid := hmin i _ hm
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      at hmid
    have hpar := parallelogram_law_with_norm 𝕜 (x i) (x j)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hmid 2
    nlinarith
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    have hn : Tendsto (fun k => ‖x k‖ ^ 2) atTop (𝓝 (b ^ 2)) := ht.pow 2
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hn.eventually (lt_mem_nhds (show b ^ 2 - ε ^ 2 / 2 < b ^ 2 by nlinarith)))
    refine ⟨N, fun j hj => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hupper : ‖x j‖ ≤ b := le_ciSup hbb j
    have hbound := hnear N j hj
    have hlow := hN N le_rfl
    change b ^ 2 - ε ^ 2 / 2 < ‖x N‖ ^ 2 at hlow
    have hs := pow_le_pow_left₀ (norm_nonneg _) hupper 2
    nlinarith [norm_nonneg (x N - x j)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hyK (k : ℕ) : y ∈ K k :=
    (hK k).mem_of_tendsto hy (eventually_atTop.2 ⟨k, fun j hj => hnest hj (hx j).1⟩)
  refine ⟨y, (hyK 0).1, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hz
    obtain ⟨k, hk⟩ := exists_nat_gt (‖L y - v‖)⁻¹
    have hp : 0 < ‖L y - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hdist := (hyK k).2
    change ‖L y - v‖ ≤ 1 / (k + 1 : ℝ) at hdist
    have hk' : (‖L y - v‖)⁻¹ < (k : ℝ) + 1 := by linarith
    have hh := (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).1 hdist
    have hgt := (inv_lt_iff_one_lt_mul₀ hp).1 hk'
    nlinarith
  · exact le_of_tendsto (hy.norm.pow 2) (Eventually.of_forall hb)

/-- A countable dense collection of graph tests computes the extended energy of a fibre. -/
theorem energy_eq_penalised (G : Submodule 𝕜 H) (hG : IsClosed (G : Set H))
    (L : H →L[𝕜] E) (v : E) (a : ℕ → H) (ha : ∀ j, a j ∈ G)
    (hd : (G : Set H) ⊆ closure (range a)) :
    (⨅ (x : H) (_ : x ∈ G) (_ : L x = v), ENNReal.ofReal (‖x‖ ^ 2)) =
      ⨆ k : ℕ, ⨅ j : ℕ, ENNReal.ofReal (‖a j‖ ^ 2 + (k : ℝ) * ‖L (a j) - v‖ ^ 2) := by
  let f (k : ℕ) (x : H) := ENNReal.ofReal (‖x‖ ^ 2 + (k : ℝ) * ‖L x - v‖ ^ 2)
  let b := ⨆ k : ℕ, ⨅ j : ℕ, f k (a j)
  have hf (k : ℕ) : Continuous (f k) :=
    ENNReal.continuous_ofReal.comp
      (continuous_norm.pow 2 |>.add (continuous_const.mul
        ((L.continuous.sub continuous_const).norm.pow 2)))
  change _ = b
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨c, hc, hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hcpos : 0 < (c : ℝ) := by
      have h : (0 : ℝ≥0∞) < (c : ℝ≥0∞) := (show 0 ≤ b from zero_le).trans_lt hc
      exact_mod_cast h
    have hC : b < ENNReal.ofReal (c : ℝ) := by simpa using hc
    have he (k : ℕ) : ∃ j, f k (a j) < ENNReal.ofReal (c : ℝ) :=
      iInf_lt_iff.mp ((le_iSup (fun k => ⨅ j, f k (a j)) k).trans_lt hC)
    have happ (k : ℕ) : ∃ x ∈ G, ‖x‖ ^ 2 ≤ (c : ℝ) ∧
        ‖L x - v‖ ≤ 1 / (k + 1 : ℝ) := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((c : ℝ) * (k + 1 : ℝ) ^ 2)
      obtain ⟨j, hj⟩ := he m
      have hj' : ‖a j‖ ^ 2 + (m : ℝ) * ‖L (a j) - v‖ ^ 2 < (c : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff hcpos).1 hj
      refine ⟨a j, ha j, ?_, ?_⟩
      · nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg ‖L (a j) - v‖)]
      · apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
        by_contra! hbad
        have hsq : 1 < (‖L (a j) - v‖ * (k + 1 : ℝ)) ^ 2 := by nlinarith
        have hn : (c : ℝ) ≤ (c : ℝ) * (‖L (a j) - v‖ * (k + 1 : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq.le c.coe_nonneg
          simpa using this
        have hmul := mul_le_mul_of_nonneg_right hm.le (sq_nonneg ‖L (a j) - v‖)
        nlinarith only [hn, hmul, hj', sq_nonneg ‖a j‖]
    obtain ⟨x, hx, hxv, hxc⟩ := exists_preimage_of_approx G hG L v (c : ℝ) happ
    have hle : (⨅ (x : H) (_ : x ∈ G) (_ : L x = v), ENNReal.ofReal (‖x‖ ^ 2)) ≤
        ENNReal.ofReal (c : ℝ) :=
      (iInf_le_of_le x (iInf_le_of_le hx (iInf_le _ hxv))).trans (ENNReal.ofReal_le_ofReal hxc)
    exact hc'.not_ge (by simpa using hle)
  · refine iSup_le fun k => le_iInf fun x => le_iInf fun hx => le_iInf fun hv => ?_
    have hcl : IsClosed {y : H | (⨅ j, f k (a j)) ≤ f k y} :=
      isClosed_le continuous_const (hf k)
    have hle := closure_minimal (show range a ⊆ {y : H | (⨅ j, f k (a j)) ≤ f k y} from
      fun _ ⟨j, hj⟩ => hj ▸ iInf_le (fun j => f k (a j)) j) hcl (hd hx)
    change (⨅ j, f k (a j)) ≤ f k x at hle
    simpa [f, hv] using hle

end SigmaModel.CostExteriorTwo
