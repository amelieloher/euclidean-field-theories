module

public import SigmaModel.Proofs.Loc.Near.ExponentBounds
public import SigmaModel.Proofs.Loc.Near.MaskGeometry
public import SigmaModel.Proofs.Loc.Near.CutoffScales
import SigmaModel.Proofs.Loc.SiteSums.Scales
import Mathlib.Tactic.Linarith

/-! Uniform deterministic estimates with the logarithmic radii of
`LocDerivativeNear` (L2862–L2864 and L3002–L3008). -/

public section

open Filter

namespace SigmaModel.LocNear

@[expose] def ShortNear {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G) (b : ℝ)
    (S : Finset G) (q : Config G n) : Prop :=
  ∀ e : EdgeOf G,
    (∃ x ∈ S, (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤ Real.log b ^ 20) →
      ‖T.diff q e‖ ≤ (Real.sqrt b)⁻¹ * Real.log b ^ 8

theorem incident_short {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G) {b u : ℝ}
    (S : Finset G) (q : Config G n) (hshort : ShortNear T b S q)
    (hu : (Real.sqrt b)⁻¹ * Real.log b ^ 8 ≤ u) :
    ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff q e‖ ≤ u := by
  intro e he
  apply (hshort e ?_).trans hu
  have h : 0 ≤ Real.log b ^ 20 := by positivity
  rcases he with h₁ | h₂
  · exact ⟨_, h₁, by simpa [ObsLoads.graphDist_self] using h⟩
  · exact ⟨_, h₂, by simpa [ObsLoads.graphDist_self] using h⟩

private theorem mask_buffer {R : ℝ} (hR : 0 < R) :
    ∀ᶠ b : ℝ in atTop, ∀ u, b⁻¹ ≤ u →
      Real.log b ^ 20 / 2 + R * Real.log (2 / u) + 1 ≤ Real.log b ^ 20 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * (R + 1))] with b hb hs u hu
  have hb' := zero_lt_one.trans_le hb
  have hu' := (inv_pos.mpr hb').trans_le hu
  have h2 : 2 / u ≤ 2 * b := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa using inv_anti₀ (inv_pos.mpr hb') hu
  have h := Real.log_le_log (show 0 < 2 / u by positivity) h2
  rw [Real.log_mul (by norm_num) hb'.ne'] at h
  let s := Real.log b
  have hs' : 4 * (R + 1) ≤ s := hs
  have hs1 : 1 ≤ s := by linarith
  have hs2 : s ^ 2 ≤ s ^ 20 := pow_le_pow_right₀ hs1 (by decide)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]
  have hcut : R * Real.log (2 / u) ≤ R * (1 + s) :=
    mul_le_mul_of_nonneg_left (by linarith) hR.le
  have hprod := mul_le_mul_of_nonneg_right hs' (show 0 ≤ s by linarith)
  have hsR : R + 1 ≤ (R + 1) * s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ R + 1)
  change s ^ 20 / 2 + R * Real.log (2 / u) + 1 ≤ s ^ 20
  nlinarith

theorem near_exponent_bounds (n : ℕ) {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C_L : ℝ}
    (K : StepRules) (hv : K.geom.IsValid φ L C_L) (hc₀ : K.geom.c₀ ≤ 1) (σ : ℕ → ℕ → ℝ)
    (hp : ∀ i, CoefBound (K.poly i) σ C_L) (P D ε : ℝ) (hP : 1000 ≤ P)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C c b₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 < b₀ ∧
      ∀ (s : StepScales n) (i : ℕ) (b : ℝ), s.P = P → s.D = D → s.InRange i b → b₀ ≤ b →
      ∀ {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
        (F : TermFamily ℝ n G) (S : Finset G) (base q : Config G n),
        F.IsRegular T 8 (s.M i) (s.u i) 64 (s.δ i) → ShortNear T b S base →
        (∀ x, ‖(q x : Amb n) - base x‖ ≤ ε * s.u i / 8) →
        ∀ w : LocWord G n, 1 ≤ w.length → w.length ≤ 8 → w.IsUnit →
        (∀ c ∈ w, c.1 ∈ S) →
        |locWordDeriv w (locExponent T K i b (s.u i) F false 0 base) q| ≤ C * b ^ 8 ∧
        |locWordDeriv w (locExponent T K i b (s.u i) F true (Real.log b ^ 14) base) q -
          locWordDeriv w (locExponent T K i b (s.u i) F false 0 base) q| ≤
          Real.exp (-c * Real.log b ^ 9) := by
  classical
  let I := Finset.Icc 1 8
  have hI : I.Nonempty := ⟨1, by simp [I]⟩
  choose C c hC hc hjet using fun k : ↥I =>
    exponent_bounds n k.1 (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2 K hv hc₀ σ hp
  let C₀ := 1 + ∑ k : ↥I, C k
  let c₀ := (Finset.univ : Finset ↥I).inf'
    ⟨⟨1, by simp [I]⟩, Finset.mem_univ _⟩ c
  let a := min (1 / (2 * K.geom.rStar)) (min c₀ (32 / 15))
  have ha : 0 < a := lt_min (by have := hv.pos.2.2; positivity)
    (lt_min ((Finset.lt_inf'_iff _).mpr (fun k _ => hc k)) (by norm_num))
  have hC₀ : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ => (hC k).le)
  obtain ⟨bs, hbs, hscale⟩ := LocSiteSums.oscillation_scales P D (by linarith)
  have hlim := (near_cutoff_scales hε hP).and ((mask_buffer hv.pos.2.2).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)).and
      (absorb_polynomial ha (show 0 < 3 * C₀ by positivity) 8 (show 2 ≤ 12 by decide))))
  obtain ⟨b', hb'⟩ := eventually_atTop.mp hlim
  refine ⟨C₀, a / 2, max bs b', hC₀, by positivity, hbs.trans_le (le_max_left _ _), ?_⟩
  intro s i b hsP hsD hr hb G _ _ T F S base q hF hshort hq w hl hw8 hw hS
  obtain ⟨hb1, _, _, hδ0, hδ⟩ :=
    hscale s i b hsP hsD hr ((le_max_left _ _).trans hb)
  obtain ⟨huM, hmask, hlog, herr⟩ := hb' b ((le_max_right _ _).trans hb)
  obtain ⟨hM, hM', hU0, hU1, hU, _, hch⟩ := huM s i hsP hr
  let U := s.u i
  let z := Real.log b
  let r := z ^ 14
  let d := z ^ 20 / 2
  let V := (w.map Prod.fst).toFinset
  have hV (a) (ha : a ∈ w) : a.1 ∈ V := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hSV : V ⊆ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hS a ha
  have hcap : V.card ≤ w.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
  let k : ↥I := ⟨w.length, Finset.mem_Icc.mpr ⟨hl, hw8⟩⟩
  have hCk : C k ≤ C₀ := (Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ k)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hc₀' : c₀ ≤ c k := Finset.inf'_le _ (Finset.mem_univ k)
  have hInv : b⁻¹ ≤ U := reciprocal_sqrt_le_cutoff hb1 hU0
  have hshortU : (Real.sqrt b)⁻¹ * Real.log b ^ 8 ≤ U := hch.trans (by
    have h := mul_le_mul_of_nonneg_right hε' hU.le
    linarith)
  have hmask' (e : EdgeOf G) (he : T.mask K.geom.rStar U base e ≠ 1) (x : G) (hx : x ∈ V) :
      d ≤ (T.graphDist e.1 x : ℝ) := by
    by_contra! he'
    rw [ObsLoads.graphDist_symm T e.1 x] at he'
    exact he (mask_eq_one_near T base e x hv.pos.2.2 hU he'.le (hmask U hInv)
      (fun f hf => (hshort f ⟨x, hSV hx, hf⟩).trans hshortU))
  have hrad : 8 ≤ r := by
    have h : (2 : ℝ) ^ 14 ≤ z ^ 14 := pow_le_pow_left₀ (by norm_num) hlog _
    exact (by norm_num : (8 : ℝ) ≤ 2 ^ 14).trans h
  have hclose : ∀ x, ‖(q x : Amb n) - base x‖ ≤ U := by
    intro x
    have h := mul_le_mul_of_nonneg_right hε' hU.le
    linarith [hq x]
  obtain ⟨h₀, h₁⟩ := hjet k T i (s.M i) b U (s.δ i) r d F hF hb1 hU hU1 hInv hδ hrad
    (by dsimp [d]; positivity) V base q
    (incident_short T V base (fun e he => hshort e (by
      obtain ⟨x, hx, hd⟩ := he
      exact ⟨x, hSV hx, hd⟩)) hshortU)
    hmask' (short_under_motion T hU base q hclose) w rfl hw hcap hV
  have hb8 : b ^ w.length ≤ b ^ 8 := pow_le_pow_right₀ hb1 hw8
  refine ⟨h₀.trans (mul_le_mul hCk hb8 (by positivity) (by positivity)), h₁.trans ?_⟩
  have hs12 : z ^ 12 ≤ z ^ 20 := pow_le_pow_right₀ (by linarith) (by decide)
  have hs14 : z ^ 12 ≤ z ^ 14 := pow_le_pow_right₀ (by linarith) (by decide)
  have hfirst : Real.exp (-d / K.geom.rStar) ≤ Real.exp (-a * z ^ 12) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_mul, neg_le_neg_iff]
    have hR := hv.pos.2.2
    calc
      a * z ^ 12 ≤ (1 / (2 * K.geom.rStar)) * z ^ 20 :=
        mul_le_mul (min_le_left _ _) hs12 (by positivity) (by positivity)
      _ = d / K.geom.rStar := by
        dsimp only [d]
        rw [div_div, div_eq_inv_mul (z ^ 20), one_div]
  have hsecond : Real.exp (-c k * r) ≤ Real.exp (-a * z ^ 12) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul ((min_le_right _ _).trans ((min_le_left _ _).trans hc₀'))
      hs14 (by positivity) (hc k).le
  have hthird : Real.exp (-32 * (r / (3 * (s.M i : ℝ)))) ≤ Real.exp (-a * z ^ 12) := by
    have hm : 0 < (s.M i : ℝ) := by exact_mod_cast (show 0 < s.M i by omega)
    have h := (mul_le_mul_of_nonneg_left hM' (by norm_num : 0 ≤ (3 : ℝ)))
    have hz12 : z ^ 12 / 15 ≤ r / (3 * (s.M i : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ z ^ 12 by positivity)
      dsimp only [r, z] at *
      nlinarith only [h']
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    have ha' : a ≤ 32 / 15 := (min_le_right _ _).trans (min_le_right c₀ (32 / 15))
    have h' := mul_le_mul_of_nonneg_right ha' (show 0 ≤ z ^ 12 by positivity)
    linarith [mul_le_mul_of_nonneg_left hz12 (by norm_num : 0 ≤ (32 : ℝ))]
  calc
    _ ≤ (3 * C₀) * b ^ (8 : ℕ) * Real.exp (-a * z ^ 12) := by
      have hCk' := mul_le_mul hCk hb8 (by positivity) (by positivity)
      have htail := add_le_add (add_le_add hfirst hsecond) hthird
      nlinarith [mul_le_mul hCk' htail (show 0 ≤ Real.exp (-d / K.geom.rStar) +
        Real.exp (-c k * r) + Real.exp (-32 * (r / (3 * (s.M i : ℝ)))) by positivity)
        (by positivity)]
    _ ≤ Real.exp (-(a / 2) * z ^ 12) := by
      simpa only [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast] using herr
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_right₀ (by linarith) (show 9 ≤ 12 by decide)) (by linarith))

end SigmaModel.LocNear
