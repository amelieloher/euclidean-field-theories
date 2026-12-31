module

public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Critical.RAC1

/-!
# l.fieldenergy, stage A5: kernels on the free links with polynomial growth and exponential decay

`PD T`: `|T(p, p')| ≤ D (1 + |x_p|)^M e^{-a |x_p - x_{p'}|}` (`x_p` the base point of the link of `p`). Closed under sums
and under the contraction `Σ_{p'} A(p, p') B(p', p'')`, which converges absolutely (`PD.conv`): the base point of `p'` is
at most `|x_p| + |x_p - x_{p'}|`, the polynomial factor is absorbed by half the rate of `A`.
-/

@[expose] public section

noncomputable section

open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {b N : ℕ}

/-- The base point of the link of a free coordinate. -/
abbrev xp (p : FreeLinkZ b N) : Pt ℤ := p.1.1.1

theorem cF_nonneg (N : ℕ) : 0 ≤ YMFlow.Lib.Critical.cF N := by
  unfold YMFlow.Lib.Critical.cF
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => zero_le_one) (Finset.sum_nonneg fun _ _ => zero_le_one)

/-- **Sums over the free coordinates** of a function of the base point. -/
theorem sumF {φ : Pt ℤ → ℝ} (h0 : ∀ x, 0 ≤ φ x) (hs : Summable φ) :
    Summable (fun p : FreeLinkZ b N => φ (xp p)) ∧ ∑' p : FreeLinkZ b N, φ (xp p) ≤ YMFlow.Lib.Critical.cF N * ∑' x, φ x := by
  have h2 := YMFlow.Lib.Critical.hasSum_lab (N := N) h0 hs
  have hinj : Function.Injective (fun p : FreeLinkZ b N => p.1) := Subtype.val_injective
  have hsub : Summable fun p : FreeLinkZ b N => φ p.1.1.1 := h2.summable.comp_injective hinj
  refine ⟨hsub, ?_⟩
  have hle := tsum_comp_le_tsum_of_inj (f := fun z : (Pt ℤ × Dir) × LieIdx N => φ z.1.1) h2.summable
    (fun _ => h0 _) hinj
  refine (le_of_eq_of_le rfl hle).trans (le_of_eq ?_)
  rw [h2.tsum_eq]
  ring

/-- **Kernels with polynomial growth and exponential decay.** -/
def PD (T : FreeLinkZ b N → FreeLinkZ b N → ℝ) : Prop :=
  ∃ D : ℝ, ∃ M : ℕ, ∃ a : ℝ, 0 ≤ D ∧ 0 < a ∧
    ∀ p p', |T p p'| ≤ D * (1 + (pdist (xp p) 0 : ℝ)) ^ M * Real.exp (-(a * pdist (xp p) (xp p')))

theorem PD.of_le {T : FreeLinkZ b N → FreeLinkZ b N → ℝ} {D : ℝ} {M : ℕ} {a : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (h : ∀ p p', |T p p'| ≤ D * (1 + (pdist (xp p) 0 : ℝ)) ^ M * Real.exp (-(a * pdist (xp p) (xp p')))) : PD T :=
  ⟨D, M, a, hD, ha, h⟩

theorem PD.zero : PD (fun _ _ : FreeLinkZ b N => (0 : ℝ)) :=
  ⟨0, 0, 1, le_rfl, one_pos, fun _ _ => by simp⟩

theorem PD.neg {T : FreeLinkZ b N → FreeLinkZ b N → ℝ} (h : PD T) : PD fun p p' => -T p p' := by
  obtain ⟨D, M, a, hD, ha, hT⟩ := h
  exact ⟨D, M, a, hD, ha, fun p p' => by rw [abs_neg]; exact hT p p'⟩

theorem bound_mono {D : ℝ} {M M' : ℕ} {a a' : ℝ} (hD : 0 ≤ D) (hM : M ≤ M') (ha : a' ≤ a) (x y : Pt ℤ) :
    D * (1 + (pdist x 0 : ℝ)) ^ M * Real.exp (-(a * pdist x y)) ≤
      D * (1 + (pdist x 0 : ℝ)) ^ M' * Real.exp (-(a' * pdist x y)) := by
  have h0 : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pdist x y := Nat.cast_nonneg _
  have hp : (1 + (pdist x 0 : ℝ)) ^ M ≤ (1 + (pdist x 0 : ℝ)) ^ M' := pow_le_pow_right₀ (by linarith) hM
  have he : Real.exp (-(a * pdist x y)) ≤ Real.exp (-(a' * pdist x y)) := Real.exp_le_exp.2 (by nlinarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp hD) he (Real.exp_pos _).le (by positivity)

theorem PD.add {A B : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hA : PD A) (hB : PD B) : PD fun p p' => A p p' + B p p' := by
  obtain ⟨DA, MA, a, hDA, ha, hA⟩ := hA
  obtain ⟨DB, MB, a', hDB, ha', hB⟩ := hB
  refine ⟨DA + DB, max MA MB, min a a', by positivity, lt_min ha ha', fun p p' => ?_⟩
  calc |A p p' + B p p'| ≤ |A p p'| + |B p p'| := abs_add_le _ _
    _ ≤ DA * (1 + (pdist (xp p) 0 : ℝ)) ^ max MA MB * Real.exp (-(min a a' * pdist (xp p) (xp p'))) +
        DB * (1 + (pdist (xp p) 0 : ℝ)) ^ max MA MB * Real.exp (-(min a a' * pdist (xp p) (xp p'))) :=
        add_le_add ((hA p p').trans (bound_mono hDA (le_max_left _ _) (min_le_left _ _) _ _))
          ((hB p p').trans (bound_mono hDB (le_max_right _ _) (min_le_right _ _) _ _))
    _ = _ := by ring

theorem PD.sum {ι : Type*} (s : Finset ι) {T : ι → FreeLinkZ b N → FreeLinkZ b N → ℝ} (h : ∀ i ∈ s, PD (T i)) :
    PD fun p p' => ∑ i ∈ s, T i p p' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PD.zero (b := b) (N := N))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The pointwise bound of a contraction. -/
theorem conv_pt {DA DB a a' : ℝ} {MA MB : ℕ} (hDA : 0 ≤ DA) (hDB : 0 ≤ DB) (ha : 0 < a) (ha' : 0 < a')
    (x y z : Pt ℤ) {u v : ℝ} (hu : |u| ≤ DA * (1 + (pdist x 0 : ℝ)) ^ MA * Real.exp (-(a * pdist x y)))
    (hv : |v| ≤ DB * (1 + (pdist y 0 : ℝ)) ^ MB * Real.exp (-(a' * pdist y z))) :
    |u * v| ≤ (DA * DB * YMFlow.Lib.Series.powA MB a) * (1 + (pdist x 0 : ℝ)) ^ (MA + MB) *
      Real.exp (-(min (a / 4) a' * pdist x z)) * Real.exp (-(min (a / 4) a' * pdist x y)) := by
  have hy : (pdist y 0 : ℝ) ≤ pdist x y + pdist x 0 := by
    have h := YMFlow.Lib.LatticeSym.pdist_triangle y x 0
    rw [YMFlow.Lib.LatticeSym.pdist_comm' y x] at h
    exact_mod_cast h
  have hw : (pdist x z : ℝ) ≤ pdist x y + pdist y z := by
    exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle x y z
  set dx : ℝ := (pdist x 0 : ℝ)
  set dy : ℝ := (pdist y 0 : ℝ)
  set uu : ℝ := (pdist x y : ℝ)
  set vv : ℝ := (pdist y z : ℝ)
  set ww : ℝ := (pdist x z : ℝ)
  have hdx : 0 ≤ dx := Nat.cast_nonneg _
  have hdy : 0 ≤ dy := Nat.cast_nonneg _
  have huu : 0 ≤ uu := Nat.cast_nonneg _
  have hvv : 0 ≤ vv := Nat.cast_nonneg _
  set g := min (a / 4) a'
  have hg1 : g ≤ a / 4 := min_le_left _ _
  have hg2 : g ≤ a' := min_le_right _ _
  have hg0 : 0 < g := lt_min (by positivity) ha'
  have hpy : (1 + dy) ^ MB ≤ (1 + dx) ^ MB * (1 + uu) ^ MB := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) MB
  have hPE := YMFlow.Lib.Series.pow_exp_le MB ha huu
  have hexp : Real.exp (-(a / 2 * uu)) * Real.exp (-(a' * vv)) ≤ Real.exp (-(g * ww)) * Real.exp (-(g * uu)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hpA := YMFlow.Lib.Series.powA_nonneg MB ha
  rw [abs_mul]
  calc |u| * |v| ≤ (DA * (1 + dx) ^ MA * Real.exp (-(a * uu))) * (DB * (1 + dy) ^ MB * Real.exp (-(a' * vv))) :=
        mul_le_mul hu hv (abs_nonneg _) (by positivity)
    _ ≤ (DA * (1 + dx) ^ MA * Real.exp (-(a * uu))) * (DB * ((1 + dx) ^ MB * (1 + uu) ^ MB) *
          Real.exp (-(a' * vv))) := by gcongr
    _ = DA * DB * (1 + dx) ^ MA * (1 + dx) ^ MB * (((1 + uu) ^ MB * Real.exp (-(a * uu))) *
          Real.exp (-(a' * vv))) := by ring
    _ ≤ DA * DB * (1 + dx) ^ MA * (1 + dx) ^ MB * ((YMFlow.Lib.Series.powA MB a * Real.exp (-(a / 2 * uu))) *
          Real.exp (-(a' * vv))) := by gcongr
    _ = DA * DB * YMFlow.Lib.Series.powA MB a * (1 + dx) ^ MA * (1 + dx) ^ MB *
          (Real.exp (-(a / 2 * uu)) * Real.exp (-(a' * vv))) := by ring
    _ ≤ DA * DB * YMFlow.Lib.Series.powA MB a * (1 + dx) ^ MA * (1 + dx) ^ MB *
          (Real.exp (-(g * ww)) * Real.exp (-(g * uu))) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **The contraction of two kernels** converges absolutely and has polynomial growth and exponential decay. -/
theorem PD.conv {A B : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hA : PD A) (hB : PD B) :
    (∀ p p'', Summable fun p' => |A p p' * B p' p''|) ∧ PD fun p p'' => ∑' p', A p p' * B p' p'' := by
  obtain ⟨DA, MA, a, hDA, ha, hA⟩ := hA
  obtain ⟨DB, MB, a', hDB, ha', hB⟩ := hB
  set g := min (a / 4) a'
  have hg0 : 0 < g := lt_min (by positivity) ha'
  set K0 : ℝ := DA * DB * YMFlow.Lib.Series.powA MB a
  have hK0 : 0 ≤ K0 := mul_nonneg (mul_nonneg hDA hDB) (YMFlow.Lib.Series.powA_nonneg MB ha)
  have hrow : ∀ x : Pt ℤ, Summable fun y : Pt ℤ => (1 + (pdist x y : ℝ)) ^ 0 * Real.exp (-(g * pdist x y)) :=
    fun x => YMFlow.Lib.Series.summable_row hg0 0 x
  have hS : ∀ x : Pt ℤ, Summable (fun p : FreeLinkZ b N => (1 + (pdist x (xp p) : ℝ)) ^ 0 *
      Real.exp (-(g * pdist x (xp p)))) ∧
      ∑' p : FreeLinkZ b N, (1 + (pdist x (xp p) : ℝ)) ^ 0 * Real.exp (-(g * pdist x (xp p))) ≤
        YMFlow.Lib.Critical.cF N * YMFlow.Lib.Series.sumS 0 g := by
    intro x
    have h := sumF (b := b) (N := N) (fun y => by positivity) (hrow x)
    rw [YMFlow.Lib.Series.tsum_row] at h
    exact h
  have hpt : ∀ p p' p'' : FreeLinkZ b N, |A p p' * B p' p''| ≤
      K0 * (1 + (pdist (xp p) 0 : ℝ)) ^ (MA + MB) * Real.exp (-(g * pdist (xp p) (xp p''))) *
        ((1 + (pdist (xp p) (xp p') : ℝ)) ^ 0 * Real.exp (-(g * pdist (xp p) (xp p')))) := by
    intro p p' p''
    have h := conv_pt hDA hDB ha ha' (xp p) (xp p') (xp p'') (hA p p') (hB p' p'')
    rw [pow_zero, one_mul]
    exact h
  have hsum : ∀ p p'' : FreeLinkZ b N, Summable fun p' => |A p p' * B p' p''| := fun p p'' =>
    ((hS (xp p)).1.mul_left _).of_nonneg_of_le (fun _ => abs_nonneg _) fun p' => hpt p p' p''
  refine ⟨hsum, K0 * YMFlow.Lib.Critical.cF N * YMFlow.Lib.Series.sumS 0 g, MA + MB, g,
    mul_nonneg (mul_nonneg hK0 (cF_nonneg N)) (YMFlow.Lib.Series.sumS_nonneg 0 g), hg0, fun p p'' => ?_⟩
  have hE : 0 ≤ K0 * (1 + (pdist (xp p) 0 : ℝ)) ^ (MA + MB) * Real.exp (-(g * pdist (xp p) (xp p''))) := by
    have : (0 : ℝ) ≤ pdist (xp p) 0 := Nat.cast_nonneg _
    positivity
  have h1 : |∑' p', A p p' * B p' p''| ≤ ∑' p', |A p p' * B p' p''| := by
    have := norm_tsum_le_tsum_norm (f := fun p' => A p p' * B p' p'') (by simpa [Real.norm_eq_abs] using hsum p p'')
    simpa [Real.norm_eq_abs] using this
  refine h1.trans ?_
  calc ∑' p', |A p p' * B p' p''|
      ≤ ∑' p', K0 * (1 + (pdist (xp p) 0 : ℝ)) ^ (MA + MB) * Real.exp (-(g * pdist (xp p) (xp p''))) *
          ((1 + (pdist (xp p) (xp p') : ℝ)) ^ 0 * Real.exp (-(g * pdist (xp p) (xp p')))) :=
        Summable.tsum_le_tsum (fun p' => hpt p p' p'') (hsum p p'') ((hS (xp p)).1.mul_left _)
    _ = K0 * (1 + (pdist (xp p) 0 : ℝ)) ^ (MA + MB) * Real.exp (-(g * pdist (xp p) (xp p''))) *
          ∑' p', ((1 + (pdist (xp p) (xp p') : ℝ)) ^ 0 * Real.exp (-(g * pdist (xp p) (xp p')))) := tsum_mul_left
    _ ≤ K0 * (1 + (pdist (xp p) 0 : ℝ)) ^ (MA + MB) * Real.exp (-(g * pdist (xp p) (xp p''))) *
          (YMFlow.Lib.Critical.cF N * YMFlow.Lib.Series.sumS 0 g) := mul_le_mul_of_nonneg_left (hS (xp p)).2 hE
    _ = _ := by ring

end YMFlow.M3.Proofs.FieldEnergyS
