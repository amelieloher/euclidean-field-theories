module

public import Phi44.Statements.S7b.ColumnContraction
public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.S7.WeightRenewal
import Phi44.Proofs.S7b.Contract.Holder
import Phi44.Proofs.S7b.Contract.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! Lemma 7.8, combining the smoothed column estimates with the coarse growing envelope. -/

open Finset Filter Real
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem contract_env_rate_le {n k : ℕ} [NeZero n] {a r : ℝ} (h : r ≤ a)
    (w : TorusField n) (hw : ∀ x, 0 ≤ w x) (y : Fin k → TorusSite n) :
    env a w y ≤ env r w y := by
  apply sum_le_sum
  intro x _
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hw x)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sum_nonneg fun _ _ => coercive_dist_nonneg _ _)

private theorem contract_env_nonneg {n k : ℕ} [NeZero n] (a : ℝ)
    (w : TorusField n) (hw : ∀ x, 0 ≤ w x) (y : Fin k → TorusSite n) :
    0 ≤ env a w y :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (exp_nonneg _)

/-- The estimates at lines 1221–1223 for a fixed choice of the columns. -/
private theorem apply_column_estimates {b n k : ℕ} [NeZero b] [NeZero n]
    {r ϱ c₀ ζ B J : ℝ} (hr : 0 < r) (hζ : 0 ≤ ζ) (hB : 1 ≤ B) (hJ : 0 < J)
    (hk : k = 2 ∨ k = 4 ∨ k = 5) (hRate : 16 * (k : ℝ) ^ 2 * r ≤ ϱ)
    (hϱ : 0 ≤ ϱ) (hc₀ : ϱ ≤ c₀) (hbr : ϱ ≤ (r / 2) * b)
    (w z : TorusField (b * n)) (v z' : TorusField n)
    (hw : ∀ u, 0 ≤ w u) (hv : ∀ p, 0 ≤ v p)
    (hz : ∀ s, exp |z s| ≤ J * ∑ q, exp (-c₀ * torusDist s (scaleSite b q) / b + |z' q|))
    (V : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (hnorm : ∀ y : TorusSite n,
      let A := contractSmoothed r ϱ y (fun x => V x y)
      (∑ u, A u ^ 2 ≤ B ^ 2 * (b : ℝ) ^ 2) ∧ (∑ u, A u ^ 4 ≤ B ^ 4) ∧
      (∀ u, A u ≤ B * (b : ℝ) ^ (-ζ)) ∧ (∑ u, w u * A u ^ 2 ≤ B ^ 2 * env (2 * ϱ) v ![y]))
    (F : (Fin k → TorusSite (b * n)) → ℝ) :
    let C := (J * coerciveExpMass (r / 2)) * B ^ 5
    (k ≠ 2 → (∀ xs, |F xs| ≤ envGrowth r w xs z) → ∀ y,
      |contract (fun _ => V) F y| ≤ C * (b : ℝ) ^ (-2 * ζ) * envGrowth (4 * r) v y z') ∧
    (k = 5 → (∀ xs, |F xs| ≤ envGrowth r (fun x => √(w x)) xs z) → ∀ y,
      |contract (fun _ => V) F y| ≤
        C * (b : ℝ) ^ (-2 * ζ) * envGrowth (4 * r) (fun x => √(v x)) y z') ∧
    (k = 2 → (∀ xs, |F xs| ≤ envGrowth r (fun x => √(w x)) xs z) → ∀ y,
      |contract (fun _ => V) F y| ≤ C * b * envGrowth (4 * r) (fun x => √(v x)) y z') := by
  let L := J * coerciveExpMass (r / 2)
  let η := 4 * r * ((k : ℝ) + 2)
  let s := (b : ℝ) ^ (-ζ)
  let a : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hs : 0 ≤ s := (rpow_pos_of_pos hb _).le
  have hs' : s ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast NeZero.pos b) (neg_nonpos.mpr hζ)
  have hs2 : s ^ 2 = (b : ℝ) ^ (-2 * ζ) := by
    dsimp only [s]
    rw [pow_two, ← rpow_add hb]
    congr 1
    ring
  have hL : 0 ≤ L := mul_nonneg hJ.le (coerciveExpMass_pos (half_pos hr)).le
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hcost : 2 * η * ((k : ℝ) + 2) ≤ 4 * ϱ := by
    rcases hk with rfl | rfl | rfl <;> norm_num [η] at hRate ⊢ <;> linarith
  have hgrowth : 2 * η ≤ ϱ := by
    rcases hk with rfl | rfl | rfl <;> norm_num [η] at hRate ⊢ <;> linarith
  have hϱ' : 4 * r * ((k : ℝ) + 1) ≤ ϱ := by
    rcases hk with rfl | rfl | rfl <;> norm_num at hRate ⊢ <;> linarith
  let A (y : Fin k → TorusSite n) (i : Fin k) := contractSmoothed r ϱ (y i) (fun x => V x (y i))
  let E (y : Fin k → TorusSite n) (i : Fin k) := env (2 * ϱ) v ![y i]
  let P (y : Fin k → TorusSite n) := contractDecay η y a z'
  have hP (y) : 0 ≤ P y := contractDecay_nonneg _ _ _ _
  have hA (y i u) : 0 ≤ A y i u := contractSmoothed_nonneg _ _ _ _ _
  have hE (y i) : 0 ≤ E y i := contract_env_nonneg _ _ hv _
  have hinfty (y i u) : A y i u ≤ B * s := (hnorm (y i)).2.2.1 u
  have hweight (y i) : ∑ u, w u * A y i u ^ 2 ≤ B ^ 2 * E y i := (hnorm (y i)).2.2.2
  have hsum (w' : TorusField (b * n)) (hw' : ∀ u, 0 ≤ w' u)
      (hF : ∀ xs, |F xs| ≤ envGrowth r w' xs z) (y : Fin k → TorusSite n) :
      |contract (fun _ => V) F y| ≤ L * (P y * ∑ u, w' u * ∏ i, A y i u) :=
    contract_sum_bound hr hϱ hc₀ hbr hJ.le hη hcost hgrowth w' z z' hw' hz V F y a hF
  have henv (y i) : P y * E y i ≤ envGrowth (4 * r) v y z' := by
    refine (mul_le_mul_of_nonneg_left (contract_env_rate_le ?_ v hv ![y i]) (hP y)).trans
      (contract_decay_env hr.le le_rfl hϱ' v z' hv y a i)
    linarith only [hϱ]
  have hroot (y i) : P y * √(E y i) ≤ envGrowth (4 * r) (fun x => √(v x)) y z' :=
    (mul_le_mul_of_nonneg_left (contract_sqrt_env ϱ v hv (y i)) (hP y)).trans
      (contract_decay_env hr.le le_rfl hϱ' _ z' (fun _ => sqrt_nonneg _) y a i)
  have hAvg (y) : P y * ((E y a + E y j) / 2) ≤ envGrowth (4 * r) v y z' := by
    linarith only [henv y a, henv y j]
  have hHalf (w' : TorusField (b * n)) (v' : TorusField n) (hw' : ∀ u, 0 ≤ w' u)
      (hF : ∀ xs, |F xs| ≤ envGrowth r w' xs z) (y : Fin k → TorusSite n)
      {K T : ℝ} (hK : 0 ≤ K) (hS : ∑ u, w' u * ∏ i, A y i u ≤ K * T)
      (hT : P y * T ≤ envGrowth (4 * r) v' y z') :
      |contract (fun _ => V) F y| ≤ (L * K) * envGrowth (4 * r) v' y z' := by
    calc
      _ ≤ L * (P y * (K * T)) := (hsum w' hw' hF y).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (hP y)) hL)
      _ = (L * K) * (P y * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (mul_nonneg hL hK)
  refine ⟨?_, ?_, ?_⟩
  · intro hk2 hF y
    have hk' : k = 4 ∨ k = 5 := hk.resolve_left hk2
    have hS : ∑ u, w u * ∏ i, A y i u ≤ B ^ 5 * s ^ 2 * ((E y a + E y j) / 2) :=
      contract_holder_full hk' (A y) w B s (E y) hB hs hs' (hE y) hw (hA y) (hinfty y) (hweight y)
    simpa only [← mul_assoc, hs2] using
      hHalf w v hw hF y (show 0 ≤ B ^ 5 * s ^ 2 by positivity) hS (hAvg y)
  · intro hk5 hF y
    have hS : ∑ u, √(w u) * ∏ i, A y i u ≤ B ^ 5 * s ^ 2 * √(E y a) := by
      subst k
      exact contract_holder_five (A y) w hB₀ hs hw (hA y) (hinfty y)
        (fun i => (hnorm (y i)).2.1) (hweight y a)
    simpa only [← mul_assoc, hs2] using
      hHalf _ _ (fun _ => sqrt_nonneg _) hF y (show 0 ≤ B ^ 5 * s ^ 2 by positivity) hS (hroot y a)
  · intro hk2 hF y
    have hS : ∑ u, √(w u) * ∏ i, A y i u ≤ B ^ 5 * (b : ℝ) * √(E y a) := by
      have hh : ∑ u, √(w u) * ∏ i, A y i u ≤ B ^ 2 * (b : ℝ) * √(E y a) := by
        subst k
        exact contract_holder_two (A y) w hB₀ hb.le hw (hnorm (y 1)).1 (hweight y a)
      refine hh.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (show 2 ≤ (5 : ℕ) by decide)) hb.le)
        (sqrt_nonneg _)
    simpa only [← mul_assoc] using
      hHalf _ _ (fun _ => sqrt_nonneg _) hF y (show 0 ≤ B ^ 5 * (b : ℝ) by positivity) hS (hroot y a)

/-- Lemma 7.8 (paper lines 1190–1224), conditional on Lemma 7.6 and Proposition 7.7. -/
public theorem columnContraction_of (h1 : Phi44.CoercivityWithMultiplier.Stmt)
    (h2 : Phi44.WeightRenewal.Stmt) : Phi44.ColumnContraction.Stmt := by
  classical
  unfold CoercivityWithMultiplier.Stmt at h1
  unfold WeightRenewal.Stmt at h2
  unfold ColumnContraction.Stmt
  obtain ⟨_, _, U, hU, h1⟩ := h1
  filter_upwards [h1, (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with c₀ h1 hc₀
  have hcpos : 0 < c₀ := hc₀
  filter_upwards [h1, h2, Ioc_mem_nhdsGT (show 0 < c₀ / 4 by positivity)] with ϱ h1 h2 hϱ
  have hϱc : 4 * ϱ ≤ c₀ := by linarith only [hϱ.2]
  filter_upwards [h1, h2] with κ h1 h2
  filter_upwards [h1, h2] with δ h1 h2
  filter_upwards [h1, h2] with Λ h1 h2
  filter_upwards [h1, (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with ζ h1 hζ
  have hζpos : 0 < ζ := hζ
  intro k hk r hr hRate Cbar hCbar
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hr' : r / 2 ∈ Set.Ioo 0 ϱ := by
    refine ⟨half_pos hr, ?_⟩
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hkR 2) hr.le
    linarith only [hRate, hs, hr]
  -- At line 1209 the column estimate uses the half rate. The same instance
  -- also supplies attainment and positive definiteness.
  obtain ⟨W, hW, h2⟩ := h2 (r / 2) hr'
  let M := coerciveExpMass (r / 2)
  let B := (1 + M) ^ 2 * (1 + U + W)
  let J := exp (Cbar + 4 * c₀)
  have hM : 0 < M := coerciveExpMass_pos (half_pos hr)
  have hB : 1 ≤ B := by
    dsimp only [B]
    have h1M : 1 ≤ 1 + M := by linarith
    have h1UW : 1 ≤ 1 + U + W := by linarith
    have hMsq : 1 ≤ (1 + M) ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1M 2
    exact one_le_mul_of_one_le_of_one_le hMsq h1UW
  have hJ : 0 < J := exp_pos _
  refine ⟨(J * M) * B ^ 5, by positivity, ?_⟩
  have hscale : ∀ᶠ b : ℕ in atTop, 8 * ϱ / r ≤ (b : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hsmall : ∀ᶠ b : ℕ in atTop,
      Cbar * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ (b : ℝ) ^ ζ :=
    ((tendsto_rpow_atTop hζpos).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [h1 (r / 2) hr', h2, hscale, hsmall] with b h1 h2 hscale hsmall
  obtain ⟨θ₀, hθ₀, εmax, hεmax, h2⟩ := h2
  filter_upwards [Ioc_mem_nhdsGT hθ₀.1] with θ hθ
  filter_upwards [h1, Ioc_mem_nhdsGT hεmax] with ε h1 hε
  intro instb hbOdd n instn hnEven m ν hν t ht S hSym hConv hS D w hDS hw hD z' z hz
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hbr : 4 * ϱ ≤ (r / 2) * (b : ℝ) := by
    have hh := (div_le_iff₀ hr).mp hscale
    linarith only [hh]
  have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨ht.1, ht.2.trans ?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos hb)).mpr
    have hh : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hb1 2
    simpa only [one_mul] using (hθ.2.trans (hθ₀.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans hh
  have hS' (x y) : |S x y - (refCov b m (b * n) ν t)⁻¹ x y| ≤ ε * env (r / 2) 1 ![x, y] :=
    (hS x y).trans (mul_le_mul_of_nonneg_left
      (contract_env_rate_le (half_le_self hr.le) 1 (fun _ => zero_le_one) ![x, y]) hε.1.le)
  obtain ⟨_, hinv, hAttained, _, _, hBlock, hColumns⟩ :=
    h2 θ hθ ε hε hbOdd n hnEven m ν hν t ht S hSym hConv hS' D w hDS hw hD
  have hColumns₀ := (h1 hbOdd n hnEven m ν hν t ht1 S hSym hConv hS' D w hDS hw hD).2
  let v := capacityWeight b ϱ δ D w
  have hv (y) : 0 ≤ v y := by
    have hh := (mul_nonneg (inv_nonneg.mpr (pow_nonneg hb.le _))
      (sum_nonneg (fun x _ => (hw x).1))).trans (hBlock y)
    exact nonneg_of_mul_nonneg_right hh hW
  have hsmall' : Cbar * (b : ℝ) ^ (-ζ) * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ 1 := by
    rw [rpow_neg hb.le, mul_right_comm, ← div_eq_mul_inv]
    exact (div_le_one (rpow_pos_of_pos hb _)).mpr hsmall
  have hz' := contract_exp_growth hcpos (zero_le_one.trans hCbar) hsmall' z z' hz
  refine ⟨hAttained, isUnit_iff_ne_zero.mpr hinv.det_pos.ne', ?_⟩
  intro F
  refine apply_column_estimates hr hζpos.le hB hJ hk hRate hϱ.1.le ?_ ?_ w z v z'
    (fun u => (hw u).1) hv hz' (columnMatrix b S D) ?_ F
  · linarith only [hϱc, hϱ.1]
  · linarith only [hbr, hϱ.1]
  · intro y
    obtain ⟨h₂, h₄, hinfty⟩ := hColumns₀ y
    exact contract_smoothed_bounds hr hϱ.1.le hϱc hbr hU.le hW.le
      (contract_env_nonneg _ _ hv _) y (fun x => columnMatrix b S D x y) w
      (fun u => (hw u).1) h₂ h₄ hinfty (hColumns y)

end Phi44.Proofs
