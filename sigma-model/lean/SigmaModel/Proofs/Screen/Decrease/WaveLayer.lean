module
public import SigmaModel.Proofs.Screen.Decrease.WaveCompression
public import SigmaModel.Proofs.Screen.Wave.Compression

/-! Wave layers for a constant shift of the potential, L5983–L5987.
Adapted from Screen/Wave/Layer.lean. -/

public section
open MeasureTheory
open scoped ENat Interval
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenWaveProof
variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem initial_cut_zero (s : Set ι) (ρ : ι → ℕ∞)
    (hs : ∀ x ∈ s, ρ x ≠ 0) (a : FormSp ℂ ν 1)
    (ha : IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) a a) :
    (retained s).starProjection a = 0 := by
  classical
  apply label_eq
  filter_upwards [retained_projection_apply s a, ha, Lp.coeFn_zero (Arr ℂ ι n 1) 2 ν]
    with q hp hq hzero I
  have hz : (0 : Lp (Arr ℂ ι n 1) 2 ν) q = (0 : Arr ℂ ι n 1) := hzero
  change ((retained s).starProjection a).val q I = (0 : Lp (Arr ℂ ι n 1) 2 ν) q I
  rw [hp I, hz]
  by_cases hi : (I 0).1 ∈ s
  · simpa [hi, labels, hs _ hi] using hq I
  · simp [hi]

private theorem cutoff_coupling_norm (s : Set ι) (h : ℝ) (c : ι → ι → ℝ)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (u : FormSp ℂ ν 1) : ‖coupling ν (cutWeight s h c) u‖ ≤ 4 * h ^ 2 * ‖u‖ := by
  classical
  have hs (x y : ι) : cutWeight s h c x y ≤ h ^ 2 * c x y := by
    unfold cutWeight
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (sq_nonneg _) (hc x y).2
  refine coupling_apply_le _ (by positivity) (fun x y => ?_) (fun x => ?_) (fun y => ?_) u
  · unfold cutWeight
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (hc x y).2
    · exact le_rfl
  · calc
      _ ≤ ∑ y, h ^ 2 * c x y := Finset.sum_le_sum fun y _ => hs x y
      _ ≤ _ := by rw [← Finset.mul_sum, mul_comm 4]; gcongr; exact hd x
  · calc
      _ ≤ ∑ x, h ^ 2 * c x y := Finset.sum_le_sum fun x _ => hs x y
      _ ≤ _ := by
        simp_rw [(hc _ y).1]
        rw [← Finset.mul_sum, mul_comm 4]
        gcongr
        exact hd y

private theorem cutoff_coupling_layer (h : ℝ) (c : ι → ι → ℝ) (ρ : ι → ℕ∞)
    (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1) (j : ℕ) (u : FormSp ℂ ν 1) :
    let s := {x | ((j + 1 : ℕ) : ℕ∞) ≤ ρ x}
    let r := {x | (j : ℕ∞) ≤ ρ x}
    coupling ν (cutWeight s h c) u =
      coupling ν (cutWeight s h c) ((retained r).starProjection u) := by
  classical
  intro s r
  apply coupling_eq_of_ae
  filter_upwards [retained_projection_apply r u] with q hq x y i ha
  have hc : x ∈ s ∧ y ∉ s := by
    by_contra hh
    exact ha (by simp [cutWeight, hh])
  have hb : c x y ≠ 0 := by
    intro he
    exact ha (by simp [cutWeight, he])
  have hyr : y ∈ r := by
    have ht := (show ((j + 1 : ℕ) : ℕ∞) ≤ ρ x from hc.1).trans (hρ x y hb)
    rw [Nat.cast_add, Nat.cast_one] at ht
    by_cases hy : ρ y = ⊤
    · simp [r, hy]
    · exact (ENat.lt_add_one_iff hy).mp (ENat.natCast_add_one_le_iff.mp ht)
  simpa [hyr] using (hq (fun _ => (y, i))).symm

private theorem wave_source_integral_le (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    {D : ℝ} (hfn : ∀ u, 0 ≤ f u) (hgn : ∀ u, 0 ≤ g u)
    (hfg : ∀ u, f u ≤ D * g u) (t : ℝ) :
    |∫ u in (0 : ℝ)..t, |t - u| * f u| ≤ D * |∫ u in (0 : ℝ)..t, |t - u| * g u| := by
  have hif : IntervalIntegrable (fun u => |t - u| * f u) volume 0 t :=
    (by fun_prop : Continuous (fun u => |t - u| * f u)).intervalIntegrable _ _
  have hig : IntervalIntegrable (fun u => |t - u| * g u) volume 0 t :=
    (by fun_prop : Continuous (fun u => |t - u| * g u)).intervalIntegrable _ _
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  rw [abs_of_nonneg (integral_nonneg fun u => mul_nonneg (abs_nonneg _) (hfn u)),
    abs_of_nonneg (integral_nonneg fun u => mul_nonneg (abs_nonneg _) (hgn u)),
    ← integral_const_mul]
  refine setIntegral_mono_on hif.def' (hig.const_mul D).def' measurableSet_uIoc fun u _ => ?_
  calc
    _ ≤ |t - u| * (D * g u) := mul_le_mul_of_nonneg_left (hfg u) (abs_nonneg _)
    _ = _ := mul_left_comm _ _ _

private theorem wave_layer_integral (h : ℝ) (c : ι → ι → ℝ)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1)
    (j : ℕ) (Z : ℝ → FormSp ℂ ν 1) (hZ : Continuous Z) (t : ℝ) :
    let S := retained (ν := ν) {x | ((j + 1 : ℕ) : ℕ∞) ≤ ρ x}
    let R := retained (ν := ν) {x | (j : ℕ∞) ≤ ρ x}
    let A := coupling ν (cutWeight {x | ((j + 1 : ℕ) : ℕ∞) ≤ ρ x} h c)
    |∫ u in (0 : ℝ)..t, |t - u| * ‖S.orthogonalProjectionOnto (A (Z u))‖| ≤
      4 * h ^ 2 * |∫ u in (0 : ℝ)..t, |t - u| * ‖R.starProjection (Z u)‖| := by
  intro S R A
  let f := fun u => ‖S.orthogonalProjectionOnto (A (Z u))‖
  let g := fun u => ‖R.starProjection (Z u)‖
  have hf : Continuous f :=
    (S.orthogonalProjectionOnto.continuous.comp (A.continuous.comp hZ)).norm
  have hg : Continuous g := (R.starProjection.continuous.comp hZ).norm
  apply wave_source_integral_le f g hf hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  intro u
  change ‖S.orthogonalProjectionOnto (A (Z u))‖ ≤ 4 * h ^ 2 * ‖R.starProjection (Z u)‖
  have he : A (Z u) = A (R.starProjection (Z u)) := cutoff_coupling_layer h c ρ hρ j (Z u)
  rw [he]
  exact (S.norm_orthogonalProjectionOnto_apply_le _).trans (cutoff_coupling_norm _ h c hc hd _)

private theorem compressed_layer_bound (hloc : LocalisationPair.Stmt)
    (β h k : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (hn : 3 ≤ n) (hβ : 0 < β) (hh : 1 ≤ h)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (ρ : ι → ℕ∞) (j : ℕ)
    {x v F : FormSp ℂ (expLaw ((fun u => pairPotential β c g u + k))) 1}
    {Z : ℝ → FormSp ℂ (expLaw ((fun u => pairPotential β c g u + k))) 1}
    (hx : IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) x x)
    (hv : IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) v v)
    (hF : IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) F F)
    (hZ : IsWave (hodgeGraph ℂ (expLaw ((fun u => pairPotential β c g u + k))) (fun _ => h / √β) 0)
      x v (fun _ => F) Z) (t : ℝ) :
    let ν := expLaw ((fun u => pairPotential β c g u + k))
    let s := {y | ((j + 1 : ℕ) : ℕ∞) ≤ ρ y}
    let S := retained (ν := ν) s
    let A := coupling ν (cutWeight s h c)
    ‖S.starProjection (Z t)‖ ≤ |∫ u in (0 : ℝ)..t, |t - u| *
      ‖S.orthogonalProjectionOnto (A (Z u))‖| := by
  intro ν s S A
  let G := hodgeGraph ℂ ν (fun _ => h / √β) 0
  have hS (y : ι) (hy : y ∈ s) : ρ y ≠ 0 := by
    intro he
    have hy' : ((j + 1 : ℕ) : ℕ∞) ≤ 0 := he ▸ hy
    exact (Nat.not_succ_le_zero j) (by exact_mod_cast hy')
  have hclosed := isClosed_jointGraph
    (extGraph ℂ ν (fun _ => h / √β) 0) (extGraph ℂ ν (fun _ => h / √β) 1)
    (Submodule.isClosed_topologicalClosure _)
  obtain ⟨hp, hr⟩ := SigmaModel.ScreenDecrease.hodge_cutoff s β h k c g hloc
    (by omega) hβ hh (fun a b => (hc a b).1)
  exact projected_wave_bound S G A hclosed
    (hodge_graph_dense ((pair_smooth β c g).add contDiff_const) _) hp hr
    (fun w => coupling_kills_retained s h c _ (S.starProjection_apply_mem w))
    hZ (initial_cut_zero s ρ hS x hx) (initial_cut_zero s ρ hS v hv)
    (initial_cut_zero s ρ hS F hF) t
/-- The layer estimate for a constant shift of the pair potential. -/
theorem shifted_wave_layer (hloc : LocalisationPair.Stmt)
    (β h k : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hn : 3 ≤ n) (hβ : 0 < β) (hh : 1 ≤ h)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1) :
    let ν := expLaw (fun u => pairPotential β c g u + k)
    ∀ (x v F : FormSp ℂ ν 1) (Z : ℝ → FormSp ℂ ν 1),
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) x x →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) v v →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) F F →
      IsWave (hodgeGraph ℂ ν (fun _ => h / √β) 0) x v (fun _ => F) Z →
      ∀ j : ℕ, ∃ V : ℝ → FormSp ℂ ν 1, Continuous V ∧
        (∀ t, IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z t) (V t)) ∧
        (∀ t, ‖V t‖ ≤ ‖Z t‖) ∧
        ∀ (t : ℝ) (V' : FormSp ℂ ν 1),
          IsLabelMul (fun l => if ((j + 1 : ℕ) : ℕ∞) ≤ ρ (l 0) then 1 else 0) (Z t) V' →
          ‖V'‖ ≤ 4 * h ^ 2 * |∫ u in (0 : ℝ)..t, |t - u| * ‖V u‖| := by
  classical
  intro ν x v F Z hx hv hF hZ j
  let r : Set ι := {y | (j : ℕ∞) ≤ ρ y}
  let s : Set ι := {y | ((j + 1 : ℕ) : ℕ∞) ≤ ρ y}
  let R := retained (ν := ν) r
  let S := retained (ν := ν) s
  let V := fun t => R.starProjection (Z t)
  have hV : Continuous V := R.starProjection.continuous.comp hZ.cont
  refine ⟨V, hV, ?_, fun t => R.norm_starProjection_apply_le _, ?_⟩
  · intro t
    filter_upwards [retained_projection_apply r (Z t)] with q hq I
    by_cases hi : (j : ℕ∞) ≤ ρ ((I 0).1) <;> simp [V, R, labels, hq I, r, hi]
  intro t W hW
  have hWeq : W = S.starProjection (Z t) := by
    apply label_mul_projection_unique s
    filter_upwards [hW] with q hq I
    by_cases hi : ((j + 1 : ℕ) : ℕ∞) ≤ ρ ((I 0).1) <;>
      simpa [labels, s, hi] using hq I
  rw [hWeq]
  exact (compressed_layer_bound hloc β h k c g hn hβ hh hc ρ j hx hv hF hZ t).trans
    (wave_layer_integral h c hc hd ρ hρ j Z hZ.cont t)
end SigmaModel.ScreenDecrease
