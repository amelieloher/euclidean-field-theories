module

public import SigmaModel.Proofs.Exp.Energy.Masks
public import SigmaModel.Proofs.Exp.Energy.FoldedBounds
public import SigmaModel.Proofs.Exp.Energy.KernelAction
public import SigmaModel.Proofs.Exp.Energy.MaskLoss

/-! Assigned rows and local estimates for EnergyLowerAt (L1253–L1292). -/

public section

namespace SigmaModel.EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (s : StepState n G G') (A : G' → Option Lattice)

open Classical in
/-- The energy data restricted to the region. -/
@[expose] noncomputable def data :=
  X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)

open Classical in
/-- Fine rows included in the unselected sum. -/
@[expose] noncomputable def fineAssigned : Finset (X.edges s.B) :=
  Finset.univ.filter fun e => X.Near s.m (5 / 2) (X.T.bondPlace e)

open Classical in
/-- Block rows included in the unselected sum. -/
@[expose] noncomputable def blockAssigned : Finset s.B :=
  Finset.univ.filter fun Y => X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y))

open Classical in
/-- Output bonds included in the unselected sum. -/
@[expose] noncomputable def coarseAssigned : Finset (X.T'.bondsIn s.B) :=
  Finset.univ.filter fun f => X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))

open Classical in
/-- Marked fine bonds above the input threshold, inside the region. -/
@[expose] noncomputable def longMarked : Finset (X.edges s.B) :=
  Finset.univ.filter fun e => Sum.inl e.val ∈ s.m ∧ X.u < ‖X.T.diff s.q e‖

private theorem cutRange_le (M : ℕ) : (cutRange M : ℝ) ≤ M := by
  exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)

theorem fine_marked_of_long (h : X.IsMarked s A) (hu : 0 ≤ X.u)
    (e : X.edges s.B) (he : X.Near s.m 14 (X.T.bondPlace e)) (hl : X.u < ‖X.T.diff s.q e‖) :
    Sum.inl e.val ∈ s.m := by
  by_contra hn
  linarith [h.fine' e e.property hn he]

private theorem sum_subtype_row {I J : Type} (K : I → J → ℝ) (d : I → J → ℝ)
    {a r c : ℝ} (h : KernelLe d a K r c) (S : Finset J) (i : I) :
    ∑ j : S, Real.exp (a * d i j) * ‖K i j‖ ≤ r := by
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun j => Real.exp (a * d i j) * ‖K i j‖)]
  exact ((h.1 i).1.sum_le_tsum _ (fun _ _ => by positivity)).trans (h.1 i).2

private theorem sum_subtype_col {I J : Type} (K : I → J → ℝ) (d : I → J → ℝ)
    {a r c : ℝ} (h : KernelLe d a K r c) (S : Finset I) (j : J) :
    ∑ i : S, Real.exp (a * d i j) * ‖K i j‖ ≤ c := by
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => Real.exp (a * d i j) * ‖K i j‖)]
  exact ((h.2 j).1.sum_le_tsum _ (fun _ _ => by positivity)).trans (h.2 j).2

private theorem sum_norm_unweighted {I J : Type} (K : I → J → ℝ) (d : I → J → ℝ)
    {a r c : ℝ} (h : KernelLe d a K r c) (S : Finset J) (i : I)
    (ha : 0 ≤ a) (hd : ∀ j, 0 ≤ d i j) :
    ∑ j : S, ‖K i j‖ ≤ r := by
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (sum_subtype_row K d h S i)
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd j)))

private theorem sum_smul_bound {I J : Type} [Fintype J] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : I → J → ℝ) (v : J → V)
    (i : I) {r b : ℝ} (hb : 0 ≤ b) (hK : ∑ j, ‖K i j‖ ≤ r)
    (hv : ∀ j, K i j ≠ 0 → ‖v j‖ ≤ b) : ‖∑ j, K i j • v j‖ ≤ r * b := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖K i j‖ * b := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hz : K i j = 0
      · simp [hz]
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hv j hz) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hb

theorem selected_fine_mark (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hp : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    {e : EdgeOf G} (he : Sum.inl e ∈ s.m) :
    ∃ f ∈ fineAssigned X s, f.val = e := by
  have hn : X.Near s.m 30 (X.T.bondPlace e) :=
    ⟨Sum.inl e, he, by simp only [markPlace, Sum.elim_inl, place_self]; positivity⟩
  refine ⟨⟨e, placed_fine hg hc hp hM e hn⟩, ?_, rfl⟩
  simp only [fineAssigned, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Sum.inl e, he, by
    change X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ _
    rw [place_self]
    positivity⟩

theorem selected_block_mark (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hp : X.IsPlaced s) {Y : G'} (hY : Sum.inr (Sum.inl Y) ∈ s.m) :
    ∃ Z ∈ blockAssigned X s, Z.val = Y := by
  have hn : X.Near s.m 40 (X.g.blockPlace (X.T'.lift Y)) :=
    ⟨Sum.inr (Sum.inl Y), hY, by
      simp only [markPlace, Sum.elim_inl, Sum.elim_inr, place_self]
      positivity⟩
  refine ⟨⟨Y, placed_block hg hc hp Y hn⟩, ?_, rfl⟩
  simp only [blockAssigned, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Sum.inr (Sum.inl Y), hY, by
    change X.T.placeDist _ _ ≤ (5 / 2 : ℝ) * X.M
    simp only [markPlace, Sum.elim_inl, Sum.elim_inr, place_self]
    positivity⟩

theorem selected_coarse_mark (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hp : X.IsPlaced s) (hM : (X.g.side : ℝ) ≤ X.M)
    {e : EdgeOf G'} (he : Sum.inr (Sum.inr e) ∈ s.m) :
    ∃ f ∈ coarseAssigned X s, f.val = e := by
  have hn : X.Near s.m 30 (X.g.coarsePlace (X.T'.lift e.1, e.2)) :=
    ⟨Sum.inr (Sum.inr e), he, by
      simp only [markPlace, Sum.elim_inr, place_self]
      positivity⟩
  refine ⟨⟨e, placed_coarse hg hc hp hM e hn⟩, ?_, rfl⟩
  simp only [coarseAssigned, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Sum.inr (Sum.inr e), he, by
    change X.T.placeDist _ _ ≤ (5 : ℝ) * X.M
    simp only [markPlace, Sum.elim_inr, place_self]
    positivity⟩

private theorem coarse_root_local_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : X.IsMarked s A) {c R B : ℝ} (hc' : 0 ≤ c) (hR : 0 < R)
    (hrate : 2 / R ≤ c) (hu : 0 ≤ X.u') (hR' : X.S.rStar = R)
    (hB : 0 ≤ B)
    (hroot : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' (c / X.g.side) B B (cutRange X.M))
    (f : X.T'.bondsIn s.B) (hf : X.Near s.m 9 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)))
    (hmask : (data X s A).mask' f = 1) :
    ‖(data X s A).X' (1, f)‖ ≤ 4 * B * X.u' := by
  classical
  have hd : ∀ e : EdgeOf G', 0 ≤ X.T.placeDist
      (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)) (X.g.coarsePlace (X.T'.lift e.1, e.2)) :=
    fun e => place_nonneg X.T _ _
  have hrow := sum_subtype_row _ _ hroot.kept (X.T'.bondsIn s.B) f.val
  change ‖∑ e : X.T'.bondsIn s.B, X.ker.root' f e • X.T'.diff s.V e‖ ≤ _
  by_cases hout : hasOutput s.m
  · have hm : X.T'.mask R X.u' s.V f = 1 := by
      simpa [data, StepOn.energyIn, hout, hR'] using hmask
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ e : X.T'.bondsIn s.B,
          (Real.exp (c / X.g.side * X.T.placeDist (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
            (X.g.coarsePlace (X.T'.lift e.1.1, e.1.2))) * ‖X.ker.root' f e‖) * X.u' := by
        apply Finset.sum_le_sum
        intro e _
        have hh := mask_enabled_chord X.T' s.V hu hR hm e.val
        have hsd := coarse_bond_dist X.T X.T' hg hc f.val e.val
        have he : 2 * X.T'.placeDist (X.T'.bondPlace f) (X.T'.bondPlace e) / R ≤
            c / X.g.side * X.T.placeDist (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
            (X.g.coarsePlace (X.T'.lift e.1.1, e.1.2)) := by
          rw [hsd, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hg.side_pos.ne')]
          have h := mul_le_mul_of_nonneg_right hrate
            (place_nonneg X.T' (X.T'.bondPlace f) (X.T'.bondPlace e))
          simpa only [div_mul_eq_mul_div, mul_comm] using h
        rw [norm_smul, mul_comm (Real.exp _), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hh.trans (by rw [mul_comm X.u']; exact
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hu)) (norm_nonneg _)
      _ ≤ B * X.u' := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hrow hu
      _ ≤ _ := by nlinarith only [mul_nonneg hB hu]
  · have hshort (e : X.T'.bondsIn s.B) (he : X.ker.root' f e ≠ 0) :
        ‖X.T'.diff s.V e‖ ≤ 4 * X.u' := by
      have hdist := hroot.range f.val e.val he
      have hnear : X.Near s.m 14 (X.g.coarsePlace (X.T'.lift e.1.1, e.1.2)) := by
        apply near_transfer hf
        rw [place_symm X.T]
        exact hdist.trans (by have hh := cutRange_le X.M; linarith)
      simpa [hout] using h.output e e.property hnear
    have hb := sum_norm_unweighted _ _ hroot.kept (X.T'.bondsIn s.B) f.val
      (by positivity) hd
    refine (sum_smul_bound (fun (f e : X.T'.bondsIn s.B) => X.ker.root' f e)
      (fun e => X.T'.diff s.V e) f (by positivity) hb hshort).trans ?_
    nlinarith only []

open Classical in
private theorem clipped_chord_bound (h : X.IsMarked s A) (hu : 0 ≤ X.u')
    (f : X.T'.bondsIn s.B) (hf : X.Near s.m 9 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))) :
    ‖if (data X s A).Long f then
        (X.u' / ‖X.T'.diff s.V f‖) • X.T'.diff s.V f else X.T'.diff s.V f‖ ≤ 4 * X.u' := by
  classical
  by_cases hlong : (data X s A).Long f
  · rw [ite_eq_left hlong, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpos : 0 < ‖X.T'.diff s.V f‖ := hu.trans_lt hlong.2
    rw [div_mul_cancel₀ _ hpos.ne']
    linarith
  · rw [ite_eq_right hlong]
    by_cases hout : hasOutput s.m
    · have hh : ‖X.T'.diff s.V f‖ ≤ X.u' := by
        by_contra! hn
        exact hlong ⟨by simp [data, StepOn.energyIn, hout], hn⟩
      linarith
    · have hnear := near_mono (X := X) (s := s) (show (9 : ℝ) ≤ 14 by norm_num) _ hf
      simpa [hout] using h.output f f.property hnear

theorem local_zeta_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : X.IsMarked s A) {c R B : ℝ} (hc' : 0 ≤ c) (hR : 0 < R)
    (hrate : 2 / R ≤ c) (hu : 0 ≤ X.u') (hR' : X.S.rStar = R)
    (hc₀ : X.S.c₀ ≤ 1) (hB : 1 ≤ B)
    (hroot : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' (c / X.g.side) B B (cutRange X.M))
    (r : Fin 2 × X.T'.bondsIn s.B)
    (hf : X.Near s.m 9 (X.g.coarsePlace (X.T'.lift r.2.1.1, r.2.1.2))) :
    ‖(data X s A).ζ r‖ ≤ 4 * B * X.u' := by
  classical
  have hs : √X.S.c₀ ≤ 1 := Real.sqrt_le_one.mpr hc₀
  rcases r with ⟨i, f⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [EnergyData.ζ, ite_true, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    change √X.S.c₀ * ‖if (data X s A).Long f then
      (X.u' / ‖X.T'.diff s.V f‖) • X.T'.diff s.V f else X.T'.diff s.V f‖ ≤ _
    have hnorm := clipped_chord_bound X s A h hu f hf
    exact (mul_le_mul hs hnorm (norm_nonneg _) (by norm_num)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hB hu])
  · have hmask : (data X s A).mask' f = 0 ∨ (data X s A).mask' f = 1 := by
      by_cases hout : hasOutput s.m
      · simpa [data, StepOn.energyIn, hout] using mask_binary X.T' s.V X.u' X.S.rStar f
      · simp [data, StepOn.energyIn, hout]
    simp only [EnergyData.ζ, one_ne_zero, ite_false]
    rcases hmask with hm | hm
    · rw [hm, zero_smul, norm_zero]
      positivity
    · rw [hm, one_smul]
      exact coarse_root_local_bound X s A hg hc h hc' hR hrate hu hR' (by linarith)
        hroot f hf hm

private theorem sum_embedded_norm {I J F : Type} [Fintype F]
    (K : I → J → ℝ) (d : I → J → ℝ) {a r c : ℝ} (h : KernelLe d a K r c)
    (inj : F → J) (hi : Function.Injective inj) (i : I) (ha : 0 ≤ a) (hd : ∀ j, 0 ≤ d i j) :
    ∑ j : F, ‖K i (inj j)‖ ≤ r := by
  classical
  let row := Finset.univ.image inj
  have h₀ : ∑ j : F, ‖K i (inj j)‖ = ∑ j ∈ row, ‖K i j‖ := by
    rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
  rw [h₀, Finset.sum_subtype row (fun _ => Iff.rfl)]
  exact sum_norm_unweighted K d h row i ha hd

theorem local_shift_fine (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : X.IsMarked s A) {c R B : ℝ} (hc' : 0 ≤ c) (hR : 0 < R)
    (hrate : 2 / R ≤ c) (hu : 0 ≤ X.u') (hR' : X.S.rStar = R)
    (hc₀ : X.S.c₀ ≤ 1) (hB : 1 ≤ B)
    (hroot : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' (c / X.g.side) B B (cutRange X.M))
    (hM : CutBounds (fun (ρ : RowOf G) (r : RowOf G') =>
      X.T.placeDist (X.T.bondPlace ρ.2) (X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)))
      (fun ρ r => (X.O.fold X.T X.T').isoM (Sum.inl ρ) r)
      (fun ρ r => X.ker.isoM (Sum.inl ρ) r) (c / X.g.side)
      (B / X.g.side) (B * X.g.side) (cutRange X.M))
    (e : X.edges s.B) (i : Fin 2) (he : e ∈ fineAssigned X s) :
    ‖(data X s A).zw (Sum.inl (i, e))‖ ≤ (B / X.g.side) * (4 * B * X.u') := by
  classical
  have hnear : X.Near s.m (5 / 2) (X.T.bondPlace e) := (Finset.mem_filter.mp he).2
  let inj : Fin 2 × X.T'.bondsIn s.B → RowOf G' := fun r => (r.1, r.2.val)
  have hi : Function.Injective inj := by
    intro r t h
    apply Prod.ext
    · exact congrArg (fun z : RowOf G' => z.1) h
    · exact Subtype.ext (congrArg (fun z : RowOf G' => z.2) h)
  have hrow := sum_embedded_norm _ _ hM.kept inj hi (i, e.val) (by positivity)
    (fun _ => place_nonneg X.T _ _)
  apply sum_smul_bound (fun (_ : Unit) (r : Fin 2 × X.T'.bondsIn s.B) =>
    X.ker.isoM (Sum.inl (i, e.val)) (inj r)) (data X s A).ζ () (by positivity) hrow
  intro r hr
  refine local_zeta_bound X s A hg hc h hc' hR hrate hu hR' hc₀ hB hroot r ?_
  have hd := hM.range (i, e.val) (inj r) hr
  apply near_transfer hnear
  rw [place_symm X.T]
  exact hd.trans (by have hh := cutRange_le X.M; linarith)

theorem local_shift_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : X.IsMarked s A) {c R B : ℝ} (hc' : 0 ≤ c) (hR : 0 < R)
    (hrate : 2 / R ≤ c) (hu : 0 ≤ X.u') (hR' : X.S.rStar = R)
    (hc₀ : X.S.c₀ ≤ 1) (hB : 1 ≤ B)
    (hroot : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
        (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
      (X.O.fold X.T X.T').root' X.ker.root' (c / X.g.side) B B (cutRange X.M))
    (hM : CutBounds (fun Y (r : RowOf G') => X.T.placeDist
      (X.g.blockPlace (X.T'.lift Y)) (X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)))
      (fun Y r => (X.O.fold X.T X.T').isoM (Sum.inr Y) r)
      (fun Y r => X.ker.isoM (Sum.inr Y) r) (c / X.g.side) B B (cutRange X.M))
    (Y : s.B) (hY : Y ∈ blockAssigned X s) :
    ‖(data X s A).zw (Sum.inr Y)‖ ≤ B * (4 * B * X.u') := by
  classical
  have hnear : X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) := (Finset.mem_filter.mp hY).2
  let inj : Fin 2 × X.T'.bondsIn s.B → RowOf G' := fun r => (r.1, r.2.val)
  have hi : Function.Injective inj := by
    intro r t h
    apply Prod.ext
    · exact congrArg (fun z : RowOf G' => z.1) h
    · exact Subtype.ext (congrArg (fun z : RowOf G' => z.2) h)
  have hrow := sum_embedded_norm _ _ hM.kept inj hi Y.val (by positivity)
    (fun _ => place_nonneg X.T _ _)
  apply sum_smul_bound (fun (_ : Unit) (r : Fin 2 × X.T'.bondsIn s.B) =>
    X.ker.isoM (Sum.inr Y.val) (inj r)) (data X s A).ζ () (by positivity) hrow
  intro r hr
  refine local_zeta_bound X s A hg hc h hc' hR hrate hu hR' hc₀ hB hroot r ?_
  have hd := hM.range Y.val (inj r) hr
  apply near_transfer hnear
  rw [place_symm X.T]
  exact hd.trans (by have hh := cutRange_le X.M; linarith)

theorem regional_fine_loss (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (h : X.IsMarked s A) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    {c R B C a : ℝ} (hc' : 0 ≤ c) (hR : 0 < R) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hu : 0 < X.u) (hR' : X.S.rStar = R)
    (hradius : R * Real.log (2 / X.u) ≤ X.M)
    (hroot : CutBounds (fun e f : EdgeOf G => X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f))
      (X.O.fold X.T X.T').root X.ker.root c B B (cutRange X.M))
    (hshift : ∀ e ∈ fineAssigned X s, ‖(data X s A).zw (Sum.inl (1, e))‖ ≤ a * X.u)
    (hcount : ∀ f : X.edges s.B, ∑ e ∈ fineAssigned X s,
      Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / R) ≤ C) :
    ∑ e ∈ fineAssigned X s, (if (data X s A).mask e = 0 then
      ‖(data X s A).zw (Sum.inl (1, e))‖ * ‖(data X s A).X (1, e)‖ else 0) ≤
      a * X.u * (B * C + B) * ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖ := by
  classical
  let J := longMarked X s
  let S := fineAssigned X s
  let r : X.edges s.B → ℝ := fun f => ‖X.T.diff s.q f‖
  let K : X.edges s.B → X.edges s.B → ℝ := fun e f => X.ker.root e f
  let w : X.edges s.B → X.edges s.B → ℝ := fun e f =>
    Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / R)
  have hlong (e : X.edges s.B) (he : e ∈ S) (f : X.edges s.B) (hf : X.ker.root e f ≠ 0)
      (hl : X.u < r f) : f ∈ J := by
    have hnear : X.Near s.m (5 / 2) (X.T.bondPlace e) := (Finset.mem_filter.mp he).2
    have hd := hroot.range e.val f.val hf
    have hnear' : X.Near s.m 14 (X.T.bondPlace f) := by
      apply near_transfer hnear
      rw [place_symm X.T]
      exact hd.trans (by have hh := cutRange_le X.M; linarith)
    simp only [J, longMarked, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fine_marked_of_long X s A h hu.le f hnear' hl, hl⟩
  have hmask (e : X.edges s.B) (he : e ∈ S) (hm : (data X s A).mask e = 0) :
      X.u ≤ ∑ f ∈ J, w e f * r f := by
    have hm' : X.T.mask R X.u s.q e = 0 := by simpa [data, StepOn.energyIn, hR'] using hm
    obtain ⟨f, hf, hd, hgain⟩ := mask_disabled_witness X.T s.q hu hR hm'
    have hnear : X.Near s.m (5 / 2) (X.T.bondPlace e) := (Finset.mem_filter.mp he).2
    have hnear' : X.Near s.m 14 (X.T.bondPlace f) := by
      apply near_transfer hnear
      rw [place_symm X.T]
      exact hd.trans (hradius.trans (by linarith))
    have hmem := placed_fine hg hc hP hM f
      (near_mono (X := X) (s := s) (by norm_num : (14 : ℝ) ≤ 30) _ hnear')
    let f' : X.edges s.B := ⟨f, hmem⟩
    have hf' : f' ∈ J := by
      simp only [J, longMarked, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fine_marked_of_long X s A h hu.le f' hnear' hf, hf⟩
    exact (by simpa [w, r, f', mul_comm] using hgain :
      X.u ≤ w e f' * r f').trans
      (Finset.single_le_sum (f := fun g => w e g * r g)
        (fun g _ => by dsimp [w, r]; positivity) hf')
  have hX (e : X.edges s.B) (he : e ∈ S) :
      ‖(data X s A).X (1, e)‖ ≤ B * X.u + ∑ f ∈ J, |K e f| * r f := by
    change ‖∑ f : X.edges s.B, K e f • X.T.diff s.q f‖ ≤ _
    have hrow := sum_norm_unweighted _ _ hroot.kept (X.edges s.B) e.val hc'
      (fun _ => place_nonneg X.T _ _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ f : X.edges s.B, (|K e f| * X.u +
          if f ∈ J then |K e f| * r f else 0) := by
        apply Finset.sum_le_sum
        intro f _
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hJ : f ∈ J
        · rw [ite_eq_left hJ]
          exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hu.le)
        · rw [ite_eq_right hJ, add_zero]
          by_cases hz : K e f = 0
          · simp [hz]
          · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact le_of_not_gt (fun hh => hJ (hlong e he f hz hh))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact add_le_add (mul_le_mul_of_nonneg_right (by
          simpa only [Real.norm_eq_abs] using hrow) hu.le) le_rfl
  have hcol (f : X.edges s.B) (hf : f ∈ J) : ∑ e ∈ S, |K e f| ≤ B := by
    have hcol' := sum_subtype_col _ _ hroot.kept (X.edges s.B) f.val
    calc
      _ ≤ ∑ e : X.edges s.B, |K e f| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ _ := by
        refine le_trans (Finset.sum_le_sum fun e _ => ?_) hcol'
        rw [Real.norm_eq_abs]
        exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg hc' (place_nonneg X.T _ _)))
  exact disabled_loss S J (data X s A).mask r
    (fun e => ‖(data X s A).zw (Sum.inl (1, e))‖) (fun e => ‖(data X s A).X (1, e)‖)
    K w a B C X.u ha hB hu.le (fun _ => norm_nonneg _)
    (fun e he => ⟨norm_nonneg _, hshift e he⟩) (fun e he => ⟨norm_nonneg _, hX e he⟩)
    (fun _ _ => (Real.exp_pos _).le) hmask hcol (fun f _ => hcount f)

end SigmaModel.EnergyLowerAt




