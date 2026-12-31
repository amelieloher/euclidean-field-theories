module

public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.Fold.BlockSupport
public import SigmaModel.Proofs.Bg.Kernels.Resolvent.BlockPoincare

/-!
# Ordinary grid coordinates for the Schur bounds

Fine sites are indexed by their block and their digit in its coordinate square.
This gives the distance comparison used in L2334–L2340.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

theorem ordinaryMat_apply (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) (i : Fin 2) :
    ((ordinaryGrid φ L).mat *ᵥ Y) i = (L : ℤ) * Y i := by
  fin_cases i <;> simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[expose] def ordinaryDigits (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) :
    (Fin 2 → Fin L) ≃ (ordinaryGrid φ L).block where
  toFun k := ⟨fun i => (k i : ℕ), (ObsGrid.ordinary_mem_block φ hL _).mpr fun i =>
    ⟨by positivity, by exact_mod_cast (k i).isLt⟩⟩
  invFun x i := ⟨(x.val i).toNat, by
    have hx := (ObsGrid.ordinary_mem_block φ hL x.val).mp x.property i
    have ht : ((x.val i).toNat : ℤ) < L := by
      rw [Int.toNat_of_nonneg hx.1]
      exact hx.2
    exact_mod_cast ht⟩
  left_inv k := by
    funext i
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    exact Int.toNat_of_nonneg ((ObsGrid.ordinary_mem_block φ hL x.val).mp x.property i).1

theorem movedDigit_index {g : StepGrid} (hg : g.IsLawful) (Y : Lattice) (k : g.block) :
    g.index (g.mat *ᵥ Y + k.val) = Y := by
  rw [add_comm, hg.index_add, (Finset.mem_filter.mp k.property).2, zero_add]

private theorem site_bijective {g : StepGrid} (hg : g.IsLawful)
    (hblock : ∀ x, g.index x = 0 → x ∈ g.block) :
    Function.Bijective (fun t : Lattice × g.block => g.mat *ᵥ t.1 + t.2.val) := by
  constructor
  · rintro ⟨Y, k⟩ ⟨Z, l⟩ h
    change g.mat *ᵥ Y + k.val = g.mat *ᵥ Z + l.val at h
    have hyz : Y = Z := by simpa only [movedDigit_index hg] using congrArg g.index h
    subst Z
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  · intro x
    let z := x - g.mat *ᵥ g.index x
    have he : z + g.mat *ᵥ g.index x = x := sub_add_cancel _ _
    have hz := hg.index_add z (g.index x)
    rw [he] at hz
    have h0 : g.index z = 0 := add_right_cancel (hz.symm.trans (zero_add _).symm)
    exact ⟨(g.index x, ⟨z, hblock z h0⟩), (add_comm _ _).trans he⟩

noncomputable def ordinarySites (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful) :
    (Lattice × (Fin 2 → Fin L)) ≃ Lattice :=
  (Equiv.refl _).prodCongr (ordinaryDigits φ hg.side_pos) |>.trans
    (Equiv.ofBijective _ (site_bijective hg fun x hx =>
      (ObsGrid.mem_block_iff_index hg x).mpr hx))

theorem ordinarySites_apply (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    (Y : Lattice) (k : Fin 2 → Fin L) (i : Fin 2) :
    ordinarySites φ hg (Y, k) i = (L : ℤ) * Y i + (k i : ℕ) := by
  change ((ordinaryGrid φ L).mat *ᵥ Y) i + (k i : ℕ) = _
  rw [ordinaryMat_apply]

theorem ordinarySites_index (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    (Y : Lattice) (k : Fin 2 → Fin L) : (ordinaryGrid φ L).index (ordinarySites φ hg (Y, k)) = Y :=
  movedDigit_index hg Y (ordinaryDigits φ hg.side_pos k)

theorem ordinarySites_avg (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    (Y : Lattice) (k : Fin 2 → Fin L) :
    (ordinaryGrid φ L).avg Y (ordinarySites φ hg (Y, k)) =
      (ordinaryGrid φ L).weight (ordinaryDigits φ hg.side_pos k) := by
  simp only [StepGrid.avg]
  change (ordinaryGrid φ L).weight
    ((ordinaryGrid φ L).mat *ᵥ Y + _ - (ordinaryGrid φ L).mat *ᵥ Y) = _
  rw [add_sub_cancel_left]
  rfl

private theorem block_weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x : Lattice) : 0 ≤ g.weight x := by
  unfold StepGrid.weight StepGrid.rawWeight
  refine div_nonneg ?_ hg.mass_pos.le
  split_ifs
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

private theorem block_weight_sum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    (∑ x : g.block, g.weight x) = 1 := by
  rw [Finset.sum_coe_sort g.block g.weight]
  unfold StepGrid.weight
  rw [← Finset.sum_div, div_self hg.mass_pos.ne']

theorem ordinarySites_step (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    (Y : Lattice) (k : Fin 2 → Fin L) (i : Fin 2) (hi : (k i : ℕ) + 1 < L) :
    ordinarySites φ hg (Y, Function.update k i ⟨(k i : ℕ) + 1, hi⟩) =
      ordinarySites φ hg (Y, k) + unitStep i := by
  funext j
  rw [Pi.add_apply, ordinarySites_apply, ordinarySites_apply]
  by_cases hj : j = i
  · subst j
    simp [unitStep, add_assoc]
  · simp [Function.update_of_ne hj, unitStep, Pi.single_eq_of_ne hj]

noncomputable def ordinaryMean (φ : ℝ → ℝ) {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    (u : Lattice → ℂ) (Y : Lattice) : ℂ :=
  ∑ k : Fin 2 → Fin L,
    ((ordinaryGrid φ L).weight (ordinaryDigits φ hg.side_pos k) : ℂ) *
      u (ordinarySites φ hg (Y, k))

private theorem ordinary_block_poincare {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ (L + 1)).IsRegular A) (hA : 0 ≤ A 0) (u : Lattice → ℂ)
    (Y : Lattice) :
    (∑ k : Fin 2 → Fin (L + 1), ‖u (ordinarySites φ hg.lawful (Y, k))‖ ^ 2) ≤
      4 * A 0 * (L + 1 : ℝ) ^ 2 *
        (∑ k : Fin 2 → Fin (L + 1), ∑ i,
          ‖u (ordinarySites φ hg.lawful (Y, k) + unitStep i) -
            u (ordinarySites φ hg.lawful (Y, k))‖ ^ 2) +
        2 * (L + 1 : ℝ) ^ 2 * ‖ordinaryMean φ hg.lawful u Y‖ ^ 2 := by
  let g := ordinaryGrid φ (L + 1)
  let w (k : Fin 2 → Fin (L + 1)) := g.weight (ordinaryDigits φ hg.lawful.side_pos k)
  have hw (k : Fin 2 → Fin (L + 1)) : 0 ≤ w k ∧ w k ≤ A 0 / (L + 1 : ℝ) ^ 2 :=
    ⟨block_weight_nonneg hg _, by
      simpa [w, g, ordinaryGrid] using hg.weight_le (ordinaryDigits φ hg.lawful.side_pos k)⟩
  have hws : (∑ k, w k) = 1 := by
    rw [show (∑ k, w k) = ∑ x : g.block, g.weight x from
      (ordinaryDigits φ hg.lawful.side_pos).sum_comp (fun x => g.weight x)]
    exact block_weight_sum hg
  have hp := (Bg.SquareBlockPoincare.proof (A 0) hA L ℂ w hw hws
    (fun k => u (ordinarySites φ hg.lawful (Y, k)))).2
  refine hp.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [ordinarySites_step φ hg.lawful Y k i hi]
    · positivity
  · exact le_of_eq (by simp [ordinaryMean, w, g, Complex.real_smul])

theorem ordinaryGridPoincare {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ (L + 1)).IsRegular A) (hA : 0 ≤ A 0) (u : Lattice → ℂ)
    (hs : Summable (fun x => ‖u x‖ ^ 2))
    (he : Summable (fun x => ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2))
    (hm : Summable (fun Y => ‖ordinaryMean φ hg.lawful u Y‖ ^ 2)) :
    (∑' x, ‖u x‖ ^ 2) ≤ 4 * A 0 * (L + 1 : ℝ) ^ 2 *
      (∑' x, ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2) +
        2 * (L + 1 : ℝ) ^ 2 * (∑' Y, ‖ordinaryMean φ hg.lawful u Y‖ ^ 2) := by
  let e := ordinarySites φ hg.lawful
  let a (x : Lattice) := ‖u x‖ ^ 2
  let b (x : Lattice) := ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2
  have regroup (f : Lattice → ℝ) (hf : Summable f) :
      Summable (fun Y => ∑ k, f (e (Y, k))) ∧
        (∑' Y, ∑ k, f (e (Y, k))) = ∑' x, f x := by
    have hp : Summable (fun z => f (e z)) := e.summable_iff.mpr hf
    refine ⟨by simpa only [tsum_fintype] using hp.prod, ?_⟩
    rw [← e.tsum_eq f, hp.tsum_prod]
    simp only [tsum_fintype]
  obtain ⟨ha, hae⟩ := regroup a hs
  obtain ⟨hb, hbe⟩ := regroup b he
  let α := 4 * A 0 * (L + 1 : ℝ) ^ 2
  let β := 2 * (L + 1 : ℝ) ^ 2
  have h := ha.tsum_le_tsum (fun Y => ordinary_block_poincare hg hA u Y)
    ((hb.mul_left α).add (hm.mul_left β))
  rw [(hb.mul_left α).tsum_add (hm.mul_left β), tsum_mul_left, tsum_mul_left, hae, hbe] at h
  exact h

private theorem ordinaryMean_eq_sum {φ : ℝ → ℝ} {L : ℕ}
    (hg : (ordinaryGrid φ L).IsLawful) (s : Finset Lattice) (u : Lattice → ℂ)
    (hu : ∀ x ∉ s, u x = 0) (Y : Lattice) :
    ordinaryMean φ hg u Y = ∑ x ∈ s, ((ordinaryGrid φ L).avg Y x : ℂ) * u x := by
  let g := ordinaryGrid φ L
  let e := ordinarySites φ hg
  let f x := (g.avg Y x : ℂ) * u x
  have hf₀ (x : Lattice) (hx : x ∉ s) : f x = 0 := by simp [f, hu x hx]
  have hf : Summable f := summable_of_ne_finset_zero hf₀
  change _ = ∑ x ∈ s, f x
  rw [← (show (∑' x, f x) = ∑ x ∈ s, f x from tsum_eq_sum hf₀), ← e.tsum_eq f]
  have hprod : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  rw [hprod.tsum_prod, tsum_eq_single Y]
  · rw [tsum_fintype]
    simp only [ordinaryMean, f, g, e, ordinarySites_avg]
  · intro Z hZ
    rw [tsum_fintype]
    apply Finset.sum_eq_zero
    intro k _
    have hidx : g.index (e (Z, k)) ≠ Y := by simpa only [e, g, ordinarySites_index] using hZ
    change (g.avg Y (e (Z, k)) : ℂ) * u (e (Z, k)) = 0
    rw [ObsFold.avg_eq_zero_of_index_ne (g := g) hg hidx, Complex.ofReal_zero, zero_mul]

private theorem gram_entry_sum {g : StepGrid} (hg : g.IsLawful)
    (s : Finset Lattice) (x y : s) :
    (if g.index x.val = g.index y.val then g.avg (g.index x.val) x * g.avg (g.index x.val) y
      else 0) = ∑ Z ∈ s.image g.index, g.avg Z x * g.avg Z y := by
  classical
  rw [Finset.sum_eq_single_of_mem (g.index x.val) (Finset.mem_image_of_mem _ x.property)]
  · by_cases hxy : g.index x.val = g.index y.val
    · rw [ite_eq_left hxy]
    · simp [hxy, ObsFold.avg_eq_zero_of_index_ne hg (Ne.symm hxy)]
  · intro Z _ hZ
    simp [ObsFold.avg_eq_zero_of_index_ne hg (Ne.symm hZ)]

private theorem blockGram_sum {g : StepGrid} (hg : g.IsLawful) (s : Finset Lattice)
    (v : s → ℂ) :
    (∑ x : s, ∑ y : s, star (v x) *
      ((if g.index x.val = g.index y.val then g.avg (g.index x.val) x * g.avg (g.index x.val) y
        else 0 : ℝ) : ℂ) * v y).re =
        ∑ Z ∈ s.image g.index, ‖∑ x : s, (g.avg Z x : ℂ) * v x‖ ^ 2 := by
  classical
  have he (Z : Lattice) :
      (((‖∑ x : s, (g.avg Z x : ℂ) * v x‖ ^ 2 : ℝ)) : ℂ) =
      ∑ x : s, ∑ y : s, star (v x) * ((g.avg Z x : ℂ) * (g.avg Z y : ℂ)) * v y := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
      Complex.star_def]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hleft :
      (∑ x : s, ∑ y : s, star (v x) *
        ((if g.index x.val = g.index y.val then g.avg (g.index x.val) x * g.avg (g.index x.val) y
          else 0 : ℝ) : ℂ) * v y) =
        ∑ Z ∈ s.image g.index, ((‖∑ x : s, (g.avg Z x : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [gram_entry_sum hg s, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      Finset.sum_mul, he]
    let t (x y : s) (Z : Lattice) := star (v x) * ((g.avg Z x : ℂ) * (g.avg Z y : ℂ)) * v y
    calc
      _ = ∑ x : s, ∑ Z ∈ s.image g.index, ∑ y : s, t x y Z :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hleft, Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem ordinaryGramEnergy {φ : ℝ → ℝ} {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    (s : Finset Lattice) (v : s → ℂ) :
    let u (x : Lattice) := if h : x ∈ s then v ⟨x, h⟩ else 0
    Summable (fun Y => ‖ordinaryMean φ hg u Y‖ ^ 2) ∧
      (∑ x : s, ∑ y : s, star (v x) *
        ((if (ordinaryGrid φ L).index x.val = (ordinaryGrid φ L).index y.val then
          (ordinaryGrid φ L).avg ((ordinaryGrid φ L).index x.val) x *
          (ordinaryGrid φ L).avg ((ordinaryGrid φ L).index x.val) y else 0 : ℝ) : ℂ) *
          v y).re = ∑' Y, ‖ordinaryMean φ hg u Y‖ ^ 2 := by
  classical
  intro u
  let g := ordinaryGrid φ L
  have hu (x : Lattice) (hx : x ∉ s) : u x = 0 := by simp [u, hx]
  have hf (Y : Lattice) : ordinaryMean φ hg u Y = ∑ x : s, (g.avg Y x : ℂ) * v x := by
    rw [ordinaryMean_eq_sum hg s u hu, ← Finset.sum_coe_sort s (fun x => (g.avg Y x : ℂ) * u x)]
    exact Finset.sum_congr rfl fun x _ => by simp [u, x.property]
  have hz (Y : Lattice) (hY : Y ∉ s.image g.index) : ‖ordinaryMean φ hg u Y‖ ^ 2 = 0 := by
    rw [hf, Finset.sum_eq_zero]
    · simp
    · intro x _
      have hne : g.index x.val ≠ Y := fun h => hY (h ▸ Finset.mem_image_of_mem _ x.property)
      rw [ObsFold.avg_eq_zero_of_index_ne (g := g) hg hne, Complex.ofReal_zero, zero_mul]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  simpa only [hf] using blockGram_sum hg s v

end SigmaModel.DriftSchur
