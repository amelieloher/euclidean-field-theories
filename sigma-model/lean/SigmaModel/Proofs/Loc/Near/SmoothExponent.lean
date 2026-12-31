module

public import SigmaModel.Proofs.Loc.Near.SmoothWords
import SigmaModel.Proofs.Loc.Near.Ambient
public import SigmaModel.Proofs.Loc.Near.SmoothBudget
public import SigmaModel.Proofs.Loc.SiteSums.SmoothSiteSum

/-! The smooth-family part of the frozen exponent and its load tail in
`LocDerivativeNear` (L2888 and L3002–L3008). -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

open Classical in
@[expose] noncomputable def frozenSmooth (F : TermFamily ℝ n G) (u : ℝ) (keep : Finset G → Prop)
    (base q : Config G n) : ℝ :=
  ∑ o : G, ∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
    if T.Short u Y base ∧ keep P then F o P Y q else 0

open Classical in
theorem frozen_smooth_ambient {M : ℕ} {u δ : ℝ} (F : TermFamily ℝ n G)
    (hF : F.IsRegular T 8 M u 64 δ) (hu : 0 < u) (hu' : u ≤ 1) (keep : Finset G → Prop)
    (base q : Config G n) (hq : ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u) :
    ∃ f : (G → Amb n) → ℝ, ContDiffAt ℝ 8 f (Bg.ambientConfig q) ∧
      ∀ p, f (Bg.ambientConfig p) = frozenSmooth T F u keep base p := by
  obtain ⟨a, ha, _⟩ := hF.bound
  obtain ⟨C, _, hj⟩ := smooth_term_ambient 8
  have h (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) :
      ∃ f : (G → Amb n) → ℝ, ContDiffAt ℝ 8 f (Bg.ambientConfig q) ∧
        ∀ p, f (Bg.ambientConfig p) =
          if T.Short u Y base ∧ keep P then F o P Y p else 0 := by
    by_cases htest : T.Short u Y base ∧ keep P
    · obtain ⟨f, hf, hg, _⟩ := hj T o Y (F o P Y) q u (a o P Y) hu hu' (hq Y htest.1)
        (ha o P Y) (hF.smooth o P Y q (hq Y htest.1))
      exact ⟨f, hg, fun p => by simpa only [ite_eq_left htest] using hf p⟩
    · exact ⟨fun _ => 0, contDiffAt_const, fun p => by rw [ite_eq_right htest]⟩
  choose f hf he using h
  refine ⟨fun p => ∑ o, ∑ P, ∑ Y, f o P Y p, ?_, ?_⟩
  · exact ContDiffAt.sum fun o _ => ContDiffAt.sum fun P _ => ContDiffAt.sum fun Y _ => hf o P Y
  · intro p
    simp only [frozenSmooth, he]

open Classical in
private theorem smooth_word_sum (k : ℕ) (_hk : 1 ≤ k) (hk' : k ≤ 8)
    {M : ℕ} {u δ : ℝ} (F : TermFamily ℝ n G) (hF : F.IsRegular T 8 M u 64 δ)
    (hu : 0 < u) (hu' : u ≤ 1) (keep : Finset G → Prop) (base q : Config G n)
    (hq : ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u)
    (word : LocWord G n) (hlen : word.length = k) (hw : word.IsUnit) :
    let term := fun o P Y (p : Config G n) =>
      if T.Short u Y base ∧ keep P then F o P Y p else 0
    locWordDeriv word (frozenSmooth T F u keep base) q =
      ∑ o : G, ∑ P : Finset G, ∑ Y : Finset (EdgeOf G), locWordDeriv word (term o P Y) q := by
  intro term
  obtain ⟨a, ha, _⟩ := hF.bound
  obtain ⟨C, _, hj⟩ := smooth_term_ambient 8
  have h (o P Y) : ContDiffAt ℝ (word.length : ℕ) (fun t => term o P Y (locSpinFlow word t q))
      (0 : Fin word.length → ℝ) := by
    by_cases ht : T.Short u Y base ∧ keep P
    · obtain ⟨f, hf, hfs, _⟩ := hj T o Y (F o P Y) q u (a o P Y) hu hu' (hq Y ht.1)
        (ha o P Y) (hF.smooth o P Y q (hq Y ht.1))
      have hv : ContDiff ℝ (word.length : ℕ)
          (fun t => Bg.ambientConfig (locSpinFlow word t q)) := by
        simp only [spin_flow_ambient word hw]
        exact (smooth_ambient_flow word word.length).comp (contDiff_id.prodMk contDiff_const)
      have hf0 := zero_ambient_flow word hw q
      have hh : ContDiffAt ℝ (word.length : ℕ) f (Bg.ambientConfig (locSpinFlow word 0 q)) := by
        rw [hf0]
        exact hfs.of_le (by exact_mod_cast hlen ▸ hk')
      have hc := hh.comp 0 hv.contDiffAt
      change ContDiffAt ℝ (word.length : ℕ)
        (fun t => f (Bg.ambientConfig (locSpinFlow word t q))) 0 at hc
      simpa only [hf, term, ite_eq_left ht] using hc
    · simp only [term, ite_eq_right ht]
      exact contDiffAt_const
  unfold locWordDeriv frozenSmooth
  rw [iteratedFDeriv_fun_sum_apply (fun o _ =>
    ContDiffAt.sum fun P _ => ContDiffAt.sum fun Y _ => h o P Y),
    sum_apply]
  apply Finset.sum_congr rfl
  intro o _
  rw [iteratedFDeriv_fun_sum_apply (fun P _ => ContDiffAt.sum fun Y _ => h o P Y),
    sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun Y _ => h o P Y), sum_apply]

open Classical in
theorem frozen_smooth_bound (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] {n M : ℕ}
      (T : Periods G) {u δ : ℝ} (F : TermFamily ℝ n G) (_hF : F.IsRegular T 8 M u 64 δ)
      (_hu : 0 < u) (_hu' : u ≤ 1) (keep : Finset G → Prop) (base q : Config G n)
      (_hq : ∀ Y, T.Short u Y base → ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u)
      (R : ℝ) (_hR : ∀ P, keep P → R ≤ (T.load M P : ℝ))
      (word : LocWord G n) (_hlen : word.length = k) (_hw : word.IsUnit),
      |locWordDeriv word (frozenSmooth T F u keep base) q| ≤
        C * (M : ℝ) ^ 2 * δ * u⁻¹ ^ k * Real.exp (-32 * R) := by
  obtain ⟨C₁, hC₁, hterm⟩ := smooth_word_bound k hk
  obtain ⟨C₂, hC₂, hload⟩ := smooth_load_tail
  obtain ⟨C₃, hC₃, hsite⟩ := LocSmoothSiteSum.proof
  refine ⟨C₁ * C₂ * C₃ * k, by positivity, ?_⟩
  intro G _ _ n M T u δ F hF hu hu' keep base q hq R hR word hlen hw
  obtain ⟨a, ha, hbud⟩ := hsite T n 8 M u δ F hF
  let S := (word.map Prod.fst).toFinset
  have hs : S.card ≤ k := (List.toFinset_card_le _).trans_eq (by simp [hlen])
  have hδ : 0 ≤ δ := by
    obtain ⟨a', _, hb⟩ := hF.bound
    simpa using hb 0 ∅
  have hapos (o P Y) : 0 ≤ a o P Y :=
    jet_nonneg T o Y (F o P Y) (fun _ => q 0) hu.le (by
      intro e _
      simpa [Periods.diff] using (show 0 < 4 * u by positivity)) (ha o P Y)
  let B := C₁ * u⁻¹ ^ k
  let z := fun x o P Y => if x ∈ P ∧ R ≤ (T.load M P : ℝ) then a o P Y else 0
  have hbound (o P Y) :
      |locWordDeriv word (fun p => if T.Short u Y base ∧ keep P then F o P Y p else 0) q| ≤
        B * (∑ x ∈ S, z x o P Y) := by
    by_cases ht : T.Short u Y base ∧ keep P
    · simp only [ite_eq_left ht]
      by_cases hh : ∃ x ∈ S, x ∈ P
      · obtain ⟨x, hx, hxp⟩ := hh
        have h1 := hterm T o Y (F o P Y) q u (a o P Y) hu hu' (hq Y ht.1)
          (by
            obtain ⟨a', hab, haj⟩ := ha o P Y
            refine ⟨a', (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.add_le_add_right hk' 1)) ?_).trans hab,
              fun m hm => haj m (hm.trans hk')⟩
            intro m hm _
            have hm' : m ≤ 8 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hm
            have h := haj m hm' q (hq Y ht.1) 0 (fun j x v => by simp; positivity)
            exact (norm_nonneg _).trans h)
          (fun m A => (hF.smooth o P Y q (hq Y ht.1) m A).of_le (by exact_mod_cast hk'))
          word hlen hw
        have hz : a o P Y ≤ ∑ x ∈ S, z x o P Y := by
          simpa [z, hxp, hR P ht.2] using
            (Finset.single_le_sum (f := fun x => z x o P Y)
              (fun y _ => by dsimp [z]; split <;> simp [hapos]) hx)
        have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ B by positivity)
        exact h1.trans (by dsimp [B] at hh ⊢; convert hh using 1; ring)
      · rw [word_zero_of_disjoint T F hF o P Y q word (hlen ▸ hk) hw
          (fun c hc hp => hh ⟨c.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), hp⟩),
          abs_zero]
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun x _ => by dsimp [z]; split <;> simp [hapos]
    · simp only [ite_eq_right ht, locWordDeriv]
      rw [iteratedFDeriv_const_of_ne (by omega : word.length ≠ 0)]
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun x _ => by dsimp [z]; split <;> simp [hapos]
  rw [smooth_word_sum T k hk hk' F hF hu hu' keep base q hq word hlen hw]
  calc
    _ ≤ ∑ o, ∑ P, ∑ Y, B * (∑ x ∈ S, z x o P Y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => hbound o P Y)
    _ = B * ∑ x ∈ S, ∑ o, ∑ P, ∑ Y, z x o P Y := by
      simp only [← Finset.mul_sum, Finset.sum_comm (t := S)]
    _ ≤ B * (S.card * (C₂ * (C₃ * (M : ℝ) ^ 2 * δ) * Real.exp (-32 * R))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x _ => hload T M hF.scale_pos a _ (by positivity) hapos
        (fun x h hh => (hbud x h hh).trans_eq (by ring)) x R
    _ ≤ _ := by
      have hs' : (S.card : ℝ) ≤ k := by exact_mod_cast hs
      dsimp only [B]
      calc
        _ ≤ (C₁ * u⁻¹ ^ k) * (k * (C₂ * (C₃ * (M : ℝ) ^ 2 * δ) * Real.exp (-32 * R))) := by
          gcongr
        _ = _ := by ring

end SigmaModel.LocNear
