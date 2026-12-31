module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.SmoothSiteSum
import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-! One-site oscillation of the masked smooth sum (L2886–L2889). -/

public section

namespace SigmaModel.LocSiteSums

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
variable {n r M : ℕ} {u δ : ℝ} {F : TermFamily ℝ n G}

omit [Fintype G] in
private theorem jet_value_bound {o : G} {Y : Finset (EdgeOf G)} {f : Config G n → ℝ} {a : ℝ}
    (h : T.JetLe r u o Y f a) (hu : 0 < u) (p : Config G n) (hp : T.Short u Y p) :
    |f p| ≤ a := by
  obtain ⟨c, hsum, hc⟩ := h
  have hA (m : ℕ) (j : Fin m) (x : G) (v : Amb n) :
      ‖Matrix.toEuclideanLin (((0 : Fin m → G → Skew n) j x :
        Skew n) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  have hnonneg (m : ℕ) (hm : m ∈ Finset.range (r + 1)) : 0 ≤ c m :=
    (norm_nonneg _).trans
      (hc m (by simpa using hm) p (fun e he => (hp e he).trans_lt (by linarith)) 0 (hA m))
  have hzero := hc 0 (Nat.zero_le _) p
    (fun e he => (hp e he).trans_lt (by linarith)) 0 (hA 0)
  rw [iteratedFDeriv_zero_apply] at hzero
  have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 p = p := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  change ‖f (rotateSpins (0 : Fin 0 → G → Skew n) 0 p)‖ ≤ c 0 at hzero
  simpa only [hrot, Real.norm_eq_abs] using hzero.trans
    ((Finset.single_le_sum hnonneg (by simp : 0 ∈ Finset.range (r + 1))).trans hsum)

omit [Fintype G] in
open Classical in
private theorem smooth_term_delta (hF : F.IsRegular T r M u 64 δ) (hu : 0 < u)
    {a : ℝ} {o x : G} {P : Finset G} {Y : Finset (EdgeOf G)} {q q' : Config G n}
    (ha : T.JetLe r u o Y (F o P Y) a) (heq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    |(if T.Short u Y q then F o P Y q else 0) -
      (if T.Short u Y q' then F o P Y q' else 0)| ≤ if x ∈ P then 2 * a else 0 := by
  by_cases hz : F o P Y = 0
  · have ha0 : 0 ≤ a := by
      apply (abs_nonneg _).trans (jet_value_bound T ha hu (fun _ => q x) ?_)
      simp [Periods.Short, Periods.diff, hu.le]
    simp only [hz, Pi.zero_apply, ite_self, sub_self, abs_zero]
    split <;> positivity
  · obtain ⟨_, hs, _⟩ := hF.supp o P Y hz
    by_cases hx : x ∈ P
    · rw [ite_eq_left hx]
      have ha0 : 0 ≤ a := by
        apply (abs_nonneg _).trans (jet_value_bound T ha hu (fun _ => q x) ?_)
        simp [Periods.Short, Periods.diff, hu.le]
      have hh (p : Config G n) : |(if T.Short u Y p then F o P Y p else 0)| ≤ a := by
        split_ifs with hp
        · exact jet_value_bound T ha hu p hp
        · simpa using ha0
      linarith [abs_sub (if T.Short u Y q then F o P Y q else 0)
        (if T.Short u Y q' then F o P Y q' else 0), hh q, hh q']
    · have he : Set.EqOn q q' (T.sites Y : Set G) := fun y hy =>
        heq (by simpa using fun e : y = x => hx (e ▸ hs hy))
      have hd (e : EdgeOf G) (hem : e ∈ Y) : T.diff q e = T.diff q' e := by
        unfold Periods.diff
        have h₁ : e.1 ∈ T.sites Y := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hem)
        have h₂ : T.tip e ∈ T.sites Y := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hem)
        rw [he h₂, he h₁]
      have hm : T.Short u Y q = T.Short u Y q' := by
        apply propext
        constructor <;> intro h e hem
        · rw [← hd e hem]
          exact h e hem
        · rw [hd e hem]
          exact h e hem
      rw [ite_eq_right hx, hm, hF.isLocal o P Y he, sub_self, abs_zero]

open Classical in
theorem smooth_oscillation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
      {n M : ℕ} {u δ : ℝ} {F : TermFamily ℝ n G}, F.IsRegular T 8 M u 64 δ → 0 < u →
      ∀ {x : G} {q q' : Config G n}, Set.EqOn q q' ({x} : Set G)ᶜ →
      |(∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0) -
        (∑ o, ∑ P, ∑ Y, if T.Short u Y q' then F o P Y q' else 0)| ≤ C * (M : ℝ) ^ 2 * δ := by
  obtain ⟨C₀, hC₀, hsite⟩ := LocSmoothSiteSum.proof
  let price (h : ℕ) := (h : ℝ) ^ 2 * Real.exp (-64 * (h : ℝ))
  have hprice : Summable price := by
    have he : ‖Real.exp (-64)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      norm_num
    simpa only [price, ← Real.exp_nat_mul, mul_comm (-64 : ℝ)] using
      (summable_pow_mul_geometric_of_norm_lt_one 2 he)
  have hp (h : ℕ) : 0 ≤ price h := by dsimp [price]; positivity
  refine ⟨2 * C₀ * (∑' h, price h), by
    exact mul_nonneg (by positivity) (tsum_nonneg hp), ?_⟩
  intro G _ _ T n M u δ F hF hu x q q' heq
  obtain ⟨a, ha, hbud⟩ := hsite T n 8 M u δ F hF
  have hδ : 0 ≤ δ := by
    obtain ⟨N, _, hb⟩ := hF.bound
    simpa using hb x ∅
  let f (p : Config G n) (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) :=
    if T.Short u Y p then F o P Y p else 0
  let d o P Y := |f q o P Y - f q' o P Y|
  let H := (Finset.univ : Finset (Finset G)).image (T.load M)
  have hsplit (P : Finset G) (D : ℝ) :
      (∑ h ∈ H, if T.load M P = h then D else 0) = D := by
    exact Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hload (h : ℕ) :
      (∑ o, ∑ P, ∑ Y, if T.load M P = h then d o P Y else 0) ≤
        2 * C₀ * (M : ℝ) ^ 2 * δ * price h := by
    cases h with
    | zero =>
      have hz : (∑ o, ∑ P, ∑ Y, if T.load M P = 0 then d o P Y else 0) = 0 := by
        refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun P _ =>
          Finset.sum_eq_zero fun Y _ => ?_
        by_cases hload : T.load M P = 0
        · rw [ite_eq_left hload]
          by_cases hx : x ∈ P
          · have hf : F o P Y = 0 := by
              by_contra hn
              have hpos := load_pos_of_connected T hF.scale_pos (hF.supp o P Y hn).2.2 ⟨x, hx⟩
              omega
            simp [d, f, hf]
          · have hterm := smooth_term_delta T hF hu (ha o P Y) heq
            exact (abs_nonneg _).antisymm' (by simpa only [ite_eq_right hx] using hterm)
        · rw [ite_eq_right hload]
      rw [hz]
      exact mul_nonneg (by positivity) (hp 0)
    | succ h =>
      have hle (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) :
          (if T.load M P = h + 1 then d o P Y else 0) ≤
            2 * (if x ∈ P ∧ T.load M P = h + 1 then a o P Y else 0) := by
        have hterm := smooth_term_delta T hF hu (ha o P Y) heq
        by_cases hh : T.load M P = h + 1
        · by_cases hx : x ∈ P <;> simpa [hh, hx, d, f] using hterm
        · simp [hh]
      calc
        _ ≤ ∑ o, ∑ P, ∑ Y, 2 * (if x ∈ P ∧ T.load M P = h + 1 then a o P Y else 0) :=
          Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun P _ =>
            Finset.sum_le_sum fun Y _ => hle o P Y
        _ = 2 * (∑ o, ∑ P, ∑ Y,
            if x ∈ P ∧ T.load M P = h + 1 then a o P Y else 0) := by simp only [Finset.mul_sum]
        _ ≤ 2 * (C₀ * (M : ℝ) ^ 2 * ((h + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-64 * ((h + 1 : ℕ) : ℝ)) * δ) :=
          mul_le_mul_of_nonneg_left (hbud x (h + 1) (by omega)) (by norm_num)
        _ = _ := by dsimp [price]; ring
  change |(∑ o, ∑ P, ∑ Y, f q o P Y) - (∑ o, ∑ P, ∑ Y, f q' o P Y)| ≤ _
  calc
    _ ≤ ∑ o, ∑ P, ∑ Y, d o P Y := by
      simp only [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h ∈ H, ∑ o, ∑ P, ∑ Y, if T.load M P = h then d o P Y else 0 := by
      simp_rw [Finset.sum_comm (s := H), hsplit]
    _ ≤ ∑ h ∈ H, 2 * C₀ * (M : ℝ) ^ 2 * δ * price h := Finset.sum_le_sum fun h _ => hload h
    _ ≤ (2 * C₀ * (M : ℝ) ^ 2 * δ) * ∑' h, price h := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hprice.sum_le_tsum _ (fun h _ => hp h)) (by positivity)
    _ = _ := by ring

end SigmaModel.LocSiteSums
