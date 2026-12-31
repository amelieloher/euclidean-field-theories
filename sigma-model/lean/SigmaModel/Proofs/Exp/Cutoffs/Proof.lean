module

public import SigmaModel.Statements.Exp.ProductStages
import SigmaModel.Proofs.Exp.ReferenceWindows.Free
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Loc.Score.GoodGeometry
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
import SigmaModel.Proofs.Spin.ActionExpansion.Observation

/-!
# CutoffsOne (L1435–L1469, L1495–L1499)

The first chart cutoffs force the attachment cutoffs to be one. The surviving profiles
combine with the mark tests, and the reference windows restore the full normalization.
-/

public section

open Classical Finset
open scoped Matrix BigOperators RealInnerProductSpace

namespace SigmaModel.CutoffsOne

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

private noncomputable def first (x : G) : ℝ := X.cutA (X.turnSq s.V s.q x)

private noncomputable def jacobian (x : G) : ℝ :=
  (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹

private noncomputable def farChart (o : G') : Finset G :=
  (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
    ¬ X.Near s.m 14 (X.T.sitePlace x)

private theorem chart_factor (o : G') :
    1 + X.factor s (.chart o) = ((∏ x ∈ farChart X s o, first X s x : ℝ) : 𝕜) := by
  simp only [StepOn.factor, farChart, first, RCLike.ofReal_sub, RCLike.ofReal_one]
  ring

private theorem chart_product [Fintype G'] :
    (∏ o, (1 + X.factor s (.chart o))) =
      ((∏ x ∈ (X.free s.B s.m).filter (fun x => ¬ X.Near s.m 14 (X.T.sitePlace x)),
        first X s x : ℝ) : 𝕜) := by
  simp_rw [chart_factor]
  rw [← RCLike.ofReal_prod]
  congr 1
  let freeFar := (X.free s.B s.m).filter (fun x => ¬ X.Near s.m 14 (X.T.sitePlace x))
  let block := X.T.blockOf X.g X.T'
  calc
    _ = ∏ o, ∏ x ∈ freeFar.filter (fun x => block x = o), first X s x := by
      apply prod_congr rfl
      intro o _
      congr 1
      ext x
      simp only [farChart, freeFar, block, mem_filter]
      tauto
    _ = _ := Finset.prod_fiberwise freeFar block (first X s)

private theorem near_chart_product :
    (∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 14 (X.T.sitePlace x)),
      first X s x * jacobian X s x) *
      (∏ x ∈ (X.free s.B s.m).filter (fun x => ¬ X.Near s.m 14 (X.T.sitePlace x)),
        first X s x) =
      (∏ x ∈ X.free s.B s.m, first X s x) *
        ∏ x ∈ X.free s.B s.m, (X.within s.m 14 (X.T.sitePlace x) (jacobian X s x - 1) + 1) := by
  rw [prod_mul_distrib, mul_right_comm, prod_filter_mul_prod_filter_not]
  congr 1
  rw [prod_filter]
  apply prod_congr rfl
  intro x _
  by_cases h : X.Near s.m 14 (X.T.sitePlace x) <;> simp [StepOn.within, h]

private theorem second_cutoff (hKu : 0 < X.Kc * X.u) {z : ℝ}
    (hz : X.cutA z ≠ 0) : z < (2 * X.Kc * X.u) ^ 2 ∧ X.cutB z = 1 := by
  have h₁ : (X.Kc * X.u) ^ 2 < (2 * X.Kc * X.u) ^ 2 := by
    apply (sq_lt_sq₀ hKu.le (by linarith)).2
    linarith
  have h₂ : (2 * X.Kc * X.u) ^ 2 < (3 * X.Kc * X.u) ^ 2 := by
    apply (sq_lt_sq₀ (by linarith) (by linarith)).2
    linarith
  have hs : z < (2 * X.Kc * X.u) ^ 2 := by
    by_contra! h
    have hq : 1 ≤ (z - (X.Kc * X.u) ^ 2) /
        ((2 * X.Kc * X.u) ^ 2 - (X.Kc * X.u) ^ 2) :=
      (le_div_iff₀ (sub_pos.mpr h₁)).2 (by linarith)
    exact hz (by simp [StepOn.cutA, Bg.descendingCutoff, Real.smoothTransition.one_of_one_le hq])
  refine ⟨hs, ?_⟩
  have hq : (z - (2 * X.Kc * X.u) ^ 2) /
      ((3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sub_nonneg.mpr h₂.le)
  simp [StepOn.cutB, Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos hq]

private theorem attachments_one (h : ∀ x ∈ X.free s.B s.m, X.cutB (X.turnSq s.V s.q x) = 1)
    (P : Finset G') : X.att s P = 1 :=
  prod_eq_one fun x hx => h x (mem_filter.mp hx).1

private theorem exponent_product [Fintype G']
    (h : ∀ P, X.att s P = 1) :
    (∏ p : TermKind × G' × Finset G',
        (1 + ((X.att s (X.place (.term p.1 p.2.1 p.2.2 0)) : ℝ) : 𝕜) *
          (NormedSpace.exp (X.expo s p.1 p.2.1 p.2.2) - 1))) =
      NormedSpace.exp (X.total s univ) := by
  simp only [h, RCLike.ofReal_one, one_mul,
    show ∀ a : 𝕜, 1 + (a - 1) = a from fun a => by ring]
  unfold StepOn.total
  simp_rw [NormedSpace.exp_sum]
  simp only [Fintype.prod_prod_type]

private theorem placeDist_le {T : Periods G} (a b : Lattice)
    (z : {z : Lattice // T.proj z = 0}) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • (z : Lattice)) / 2 := by
  apply ciInf_le _ z
  exact ⟨0, by rintro _ ⟨w, rfl⟩; exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le⟩

private theorem placeDist_self_le (T : Periods G) (a : Lattice) : T.placeDist a a ≤ 0 := by
  simpa [euclNorm] using placeDist_le a a (⟨0, map_zero T.proj⟩ :
    {z : Lattice // T.proj z = 0})

private theorem move_place {T : Periods G} {a b c d : Lattice}
    (hd : T.proj d = 0) :
    T.placeDist a c ≤ euclNorm (a - b + 2 • d) / 2 + T.placeDist b c := by
  have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
  rw [← sub_le_iff_le_add']
  unfold Periods.placeDist at ⊢
  apply le_ciInf
  intro z
  rw [sub_le_iff_le_add']
  have h := placeDist_le a c (⟨d + z, by simp [hd, z.property]⟩ :
    {w : Lattice // T.proj w = 0})
  have he : a - c + 2 • (d + (z : Lattice)) =
      (a - b + 2 • d) + (b - c + 2 • (z : Lattice)) := by
    simp only [nsmul_add]
    abel
  change (⨅ w : {w : Lattice // T.proj w = 0}, euclNorm (a - c + 2 • (w : Lattice)) / 2)
    ≤ euclNorm (a - c + 2 • (d + (z : Lattice))) / 2 at h
  rw [he] at h
  linarith [ObsTorus.euclNorm_add_le (a - b + 2 • d) (b - c + 2 • (z : Lattice))]

private theorem block_radius {g : StepGrid} (hg : g.IsLawful) {k : Lattice} (hk : k ∈ g.block) :
    euclNorm (g.twiceCentre - 2 • k) ≤ 2 * (g.side : ℝ) := by
  rw [← neg_sub, ObsTorus.euclNorm_neg]
  have hi := (ObsGrid.mem_block_iff_index hg k).mp hk
  have hd := (IndexSpread.proof g hg k k).2.1
  rw [hi] at hd
  have hc (i : Fin 2) : (((2 • k - g.twiceCentre : Lattice) i : ℤ) : ℝ) =
      2 * ((k i : ℝ) - g.centre 0 i) := by
    simp [StepGrid.centre, Pi.sub_apply]
    ring
  unfold euclNorm StepGrid.centreDist at *
  rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2)
    from fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private theorem far_sites_free (hg : X.g.IsLawful) (hM : X.g.side ≤ X.M)
    {Y : G'} (hY : Y ∈ s.B) (hfar : ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)))
    {k : Lattice} (hk : k ∈ X.g.block) :
    X.T.siteOf X.g X.T' Y k ∈ X.free s.B s.m := by
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨Y, hY, mem_image.mpr ⟨k, hk, rfl⟩⟩, ?_⟩
  rintro ⟨m, hm, hd⟩
  let y := X.g.mat *ᵥ X.T'.lift Y
  let x := X.T.siteOf X.g X.T' Y k
  let d := X.T.lift x - (y + k)
  have hp : X.T.proj d = 0 := by
    rw [map_sub, X.T.proj_lift]
    exact sub_self x
  have he : X.g.blockPlace (X.T'.lift Y) - X.T.sitePlace x + 2 • d =
      X.g.twiceCentre - 2 • k := by
    have hc : X.g.blockPlace (X.T'.lift Y) = X.g.twiceCentre + 2 • y := by
      funext i
      simp [StepGrid.blockPlace, y]
    rw [hc]
    simp only [Periods.sitePlace, d, two_nsmul]
    abel
  have hh := move_place (a := X.g.blockPlace (X.T'.lift Y)) (b := X.T.sitePlace x)
    (c := markPlace X.g X.T X.T' m) hp
  rw [he] at hh
  have hside : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast hM
  exact hfar ⟨m, hm, by linarith [block_radius hg hk, Nat.cast_nonneg (α := ℝ) X.M]⟩

private theorem far_selector_one {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hc : Periods.IsCoarse X.g X.T X.T') (hM : X.g.side ≤ X.M)
    (hKu : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4)
    (hfirst : ∀ x ∈ X.free s.B s.m, first X s x ≠ 0) {Y : G'} (hY : Y ∈ s.B)
    (hfar : ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))) :
    selector ‖X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n))‖ = 1 := by
  apply (SpinActionExpansion.selector_eq_one_of_chart hg (s.V Y) _ ?_).1
  intro k hk
  let x := X.T.siteOf X.g X.T' Y k
  have hx := far_sites_free X s hg.lawful hM hY hfar hk
  have h := (second_cutoff X hKu (hfirst x hx)).1
  rw [StepOn.turnSq, StepOn.parent, LiftFlatScore.blockOf_siteOf hg.lawful _ _ hc Y hk] at h
  rw [norm_sub_sq_real, real_inner_comm] at h
  have hK : (2 * X.Kc * X.u) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    gcongr <;> linarith
  simp only [show ‖(s.q x : Amb n)‖ = 1 by simp, show ‖(s.V Y : Amb n)‖ = 1 by simp,
    one_pow] at h
  nlinarith


private theorem marked_near_fine {e : EdgeOf G} (he : Sum.inl e ∈ s.m) :
    X.Near s.m 14 (X.T.bondPlace e) :=
  ⟨_, he, (placeDist_self_le X.T _).trans (by positivity)⟩

private theorem marked_near_block {Y : G'} (hY : Sum.inr (Sum.inl Y) ∈ s.m) :
    X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) :=
  ⟨_, hY, (placeDist_self_le X.T _).trans (by positivity)⟩

private theorem full_edges [Fintype G] [Fintype G'] (hg : X.g.IsLawful)
    (hc : Periods.IsCoarse X.g X.T X.T') : X.edges univ = univ := by
  have hs : X.sites univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨k, hk, he⟩ := LocScore.blockOffset_exists X.T X.T' hg hc x
    exact mem_biUnion.mpr ⟨_, mem_univ _, mem_image.mpr ⟨k, hk, he⟩⟩
  simp [StepOn.edges, hs, Periods.bondsIn]

private noncomputable def restrictedDraw (A : G' → Option Lattice) (Y : G') : Option Lattice :=
  if X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) then A Y else none

private theorem profile_factor (h : ∀ P, X.att s P = 1) (a : EdgeOf G ⊕ G') :
    1 + X.factor s (.prof a) =
      ((if X.Near s.m 14 (rowPlace X.g X.T X.T' a) then 1 else
        X.profile s.q s.V (X.chosen (fun _ => none) s.q) a : ℝ) : 𝕜) := by
  rw [StepOn.factor, ← RCLike.ofReal_one, ← RCLike.ofReal_add]
  by_cases ha : X.Near s.m 14 (rowPlace X.g X.T X.T' a)
  · simp [StepOn.beyond, ha]
  · simp only [StepOn.beyond, ha, ite_false, h, one_mul]
    congr 1
    ring

private theorem join_test_products {ι : Type} [Fintype ι] (p : ι → Prop) (u v w : ι → ℝ)
    (hu : ∀ i, p i → u i = w i) (hv : ∀ i, ¬ p i → v i = w i) :
    (∏ i ∈ univ.filter p, u i) * (∏ i, if p i then 1 else v i) = ∏ i, w i := by
  rw [prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : p i
  · simp [hi, hu i hi]
  · simp [hi, hv i hi]

private theorem output_tests_one [Fintype G'] (hb : s.B = univ) (ht : X.IsTested s univ) :
    (∏ f ∈ X.T'.bondsIn s.B,
      if Sum.inr (Sum.inr f) ∈ s.m ∧ ‖X.T'.diff s.V f‖ ≤ X.u' then (0 : ℝ) else 1) = 1 := by
  apply prod_eq_one
  intro f hf
  rw [hb] at hf
  exact ite_eq_right (fun h => (not_lt_of_ge h.2) ((ht f hf).mp h.1))

private theorem tests_product [Fintype G] [Fintype G'] (hb : s.B = univ)
    (he : X.edges univ = univ) (ht : X.IsTested s univ)
    (hsel : ∀ Y, ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) →
      selector ‖X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n))‖ = 1)
    (hatt : ∀ P, X.att s P = 1) (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    ((X.markTests s act A : ℝ) : 𝕜) * (∏ a, (1 + X.factor s (.prof a))) =
      ((X.allTests s act (restrictedDraw X s A) : ℝ) : 𝕜) := by
  simp_rw [profile_factor X s hatt]
  rw [← RCLike.ofReal_prod, ← RCLike.ofReal_mul]
  congr 1
  rw [Fintype.prod_sum_type]
  unfold StepOn.markTests StepOn.allTests
  dsimp only
  rw [output_tests_one X s hb ht, mul_one, hb, he, mul_mul_mul_comm]
  congr 1
  · apply join_test_products
    · intro e _
      rfl
    · intro e h
      have hm : Sum.inl e ∉ s.m := fun hm => h (marked_near_fine X s hm)
      rw [ite_eq_right hm]
      rfl
  · apply join_test_products
    · intro Y h
      simp [StepOn.profile, StepOn.chosen, StepOn.choiceWeight, restrictedDraw, h]
    · intro Y h
      have hm : Sum.inr (Sum.inl Y) ∉ s.m := fun hm => h (marked_near_block X s hm)
      simp [hm, StepOn.profile, StepOn.chosen, StepOn.choiceWeight, restrictedDraw, h, hsel Y h]


private theorem distribute_chart (C D : ℝ) (P E : 𝕜) :
    ((C *
        (∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 14 (X.T.sitePlace x)),
          first X s x * jacobian X s x) * D : ℝ) : 𝕜) *
        (P * ((∏ x ∈ (X.free s.B s.m).filter (fun x => ¬ X.Near s.m 14 (X.T.sitePlace x)),
          first X s x : ℝ) : 𝕜) * E) =
      ((C * D * ((∏ x ∈ X.free s.B s.m, first X s x) *
        ∏ x ∈ X.free s.B s.m, (X.within s.m 14 (X.T.sitePlace x) (jacobian X s x - 1) + 1)) :
        ℝ) : 𝕜) * P * E := by
  rw [← near_chart_product]
  simp only [RCLike.ofReal_mul]
  ring

private theorem window_sum (h : ∀ x ∈ X.free s.B s.m, ¬ X.Near s.m 4 (X.T.sitePlace x) →
    X.nu s.B s.m x = X.nuFree n (X.T.lift x)) :
    (∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
      (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) =
      ∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x)) := by
  apply sum_congr rfl
  intro x hx
  by_cases hn : X.Near s.m 4 (X.T.sitePlace x)
  · simp [StepOn.within, hn]
  · simp [StepOn.within, hn, h x hx hn]

private theorem pointwise [Fintype G] [Fintype G'] {A₀ : ℕ → ℝ}
    (hg : X.g.IsRegular A₀) (hc : Periods.IsCoarse X.g X.T X.T') (hM : X.g.side ≤ X.M)
    (hKu : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4)
    (hwin : ∀ x ∈ X.free s.B s.m, ¬ X.Near s.m 4 (X.T.sitePlace x) →
      X.nu s.B s.m x = X.nuFree n (X.T.lift x))
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice)
    (hb : s.B = univ) (ht : X.IsTested s univ) :
    ((X.marked s act A : ℝ) : 𝕜) * X.opened s =
      ((X.allTests s act (restrictedDraw X s A) *
        ((gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
          Real.exp (-X.b * X.assigned s A - ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
            ∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x)))) *
        ∏ x ∈ X.free s.B s.m, first X s x : ℝ) : 𝕜) *
      ((∏ x ∈ X.free s.B s.m, (X.within s.m 14 (X.T.sitePlace x)
        (jacobian X s x - 1) + 1) : ℝ) : 𝕜) *
      NormedSpace.exp (X.total s univ) := by
  unfold StepOn.marked StepOn.opened
  rw [chart_product, window_sum X s hwin]
  erw [distribute_chart X s]
  by_cases hprod : (∏ x ∈ X.free s.B s.m, first X s x) = 0
  · simp [hprod]
  · have hfirst := prod_ne_zero_iff.mp hprod
    have hsec (x : G) (hx : x ∈ X.free s.B s.m) :
        X.cutB (X.turnSq s.V s.q x) = 1 := (second_cutoff X hKu (hfirst x hx)).2
    have hatt := attachments_one X s hsec
    have hmark : (∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 20 (X.T.sitePlace x)),
        X.cutB (X.turnSq s.V s.q x)) = 1 :=
      prod_eq_one fun x hx => hsec x (mem_filter.mp hx).1
    have hsel (Y : G') (hy : ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))) :=
      far_selector_one X s hg hc hM hKu hsmall hfirst (hb.symm ▸ mem_univ Y) hy
    have he := exponent_product X s hatt
    have hp := tests_product X s hb (full_edges X hg.lawful hc) ht hsel hatt act A
    rw [hmark, he, mul_one]
    simp only [RCLike.ofReal_mul] at *
    calc
      _ = ((X.markTests s act A : ℝ) : 𝕜) * (∏ a, (1 + X.factor s (.prof a))) *
        (((gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
          Real.exp (-X.b * X.assigned s A - ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
            ∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x)))) : ℝ) *
        ((∏ x ∈ X.free s.B s.m, first X s x : ℝ) : 𝕜) *
        ((∏ x ∈ X.free s.B s.m, (X.within s.m 14 (X.T.sitePlace x)
          (jacobian X s x - 1) + 1) : ℝ) : 𝕜) *
        NormedSpace.exp (X.total s univ) := by push_cast; ring
      _ = _ := by rw [hp]; push_cast; ring

private theorem scales {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) (P : ℝ) {Kc : ℝ}
    (hK : 0 < Kc) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ,
      5 * L ≤ stepM n L H k ∧ 0 < Kc * stepU n L H P k ∧
        Kc * stepU n L H P k ≤ 1 / 4 := by
  obtain ⟨H₁, h₁⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (5 * (L : ℝ) + 1))
  have hε : 0 < 1 / (4 * Kc) := by positivity
  obtain ⟨H₂, h₂⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound hε)
  refine ⟨max 2 (max H₁ H₂), ?_⟩
  intro H hH k
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hHk : H ≤ stepH n L H k :=
    le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have ht : 0 < stepH n L H k := by linarith [(le_max_left _ _).trans hH]
  have hlog := h₁ _ ((le_max_left _ _).trans ((le_max_right _ _).trans (hH.trans hHk)))
  have hlog₁ : 1 ≤ Real.log (stepH n L H k) := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hM : 5 * L ≤ stepM n L H k := by
    have hh := Nat.le_ceil (Real.log (stepH n L H k) ^ 2)
    unfold stepM
    exact_mod_cast (show (5 : ℝ) * L ≤ ⌈Real.log (stepH n L H k) ^ 2⌉₊ by nlinarith)
  have hu : 0 < stepU n L H P k :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 ht)
  have hsmall : stepU n L H P k ≤ 1 / (4 * Kc) := by
    have hh := h₂ _ ((le_max_right _ _).trans ((le_max_right _ _).trans (hH.trans hHk)))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), ← Real.sqrt_eq_rpow] at hh
    exact (div_le_iff₀ (Real.sqrt_pos.2 ht)).2 hh
  refine ⟨hM, mul_pos hK hu, ?_⟩
  have hh := (le_div_iff₀ (by positivity : 0 < 4 * Kc)).1 hsmall
  linarith only [hh]

end SigmaModel.CutoffsOne

namespace SigmaModel

open CutoffsOne in
theorem CutoffsOne.proof : CutoffsOne.Stmt := by
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, h⟩ := FreeReferenceWindows.proof n Cl hn hCl
  refine ⟨m, max L₀ 1, P₀, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, ?_⟩
  intro P hP
  obtain ⟨H₀, h⟩ := h P hP
  obtain ⟨H₁, hs⟩ := scales hn ((le_max_right _ _).trans hL) P
    (zero_lt_one.trans_le (hK₀.trans hKc))
  refine ⟨max H₀ H₁, ?_⟩
  intro H hH k hk X₀ hR 𝕜 _ G G' _ _ X r δ κ hX hT _ _ s act A hb ht _hchoices
  have hwin (x : G) (hx : x ∈ X.free s.B s.m) (hx' : ¬ X.Near s.m 4 (X.T.sitePlace x)) :
      X.nu s.B s.m x = X.nuFree n (X.T.lift x) := by
    rw [hb] at hx ⊢
    exact h H ((le_max_left _ _).trans hH) k hk X₀ hR 𝕜 G G' X r δ κ hX hT s.m x hx hx'
  subst X₀
  obtain ⟨hM, hKu, hsmall⟩ := hs H ((le_max_right _ _).trans hH) k
  obtain ⟨_, _, _, _, hO, _⟩ := hR.kernels
  have hside : X.g.side ≤ X.M := by
    have hs : X.g.side ≤ 5 * L := by rcases hR.side with h | h <;> omega
    exact hs.trans (hR.scaleM.1.symm ▸ hM)
  have hp : 0 < X.Kc * X.u := by rwa [hR.scaleK, hR.scaleU.1]
  have hq : X.Kc * X.u ≤ 1 / 4 := by rwa [hR.scaleK, hR.scaleU.1]
  exact pointwise X s hO.grid hT.coarse hside hp hq hwin act A hb ht

end SigmaModel



