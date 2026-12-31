module

public import SigmaModel.Proofs.Tilt.Intermediate.Averages
public import SigmaModel.Proofs.Tilt.Intermediate.Children
public import SigmaModel.Proofs.Tilt.Intermediate.Failure
public import SigmaModel.Proofs.Tilt.Intermediate.Iteration
public import SigmaModel.Proofs.Tilt.PathCount.Steps
public import SigmaModel.Proofs.Tilt.PathExpand.Extend
public import SigmaModel.Proofs.Tilt.PathTerm.Gains
public import SigmaModel.Proofs.Tilt.PathSumAssembly.Anchor

/-!
# Iterating the linear chord bound (P2:L5661–5664)
A branch retains its already visited offsets and gains. At a new step the same
weights sum the children at every anchor, so Cauchy–Schwarz can average the anchors.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

open TiltPathTerm
open TiltPathExpand (mem_steps)
open TiltPathCount (stepsIn_castSucc notMem_stepsIn_succ)

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

abbrev Anchor (s : Schedule) := s.LevelSite true (Fin.last s.J)

/-- A branch of ordinary steps between the current and the target levels. -/
structure Branch (s : Schedule) (hs : s.Valid) (i R : ℕ) (hi d : Fin (s.J+1)) where
  offset : Fin (s.J+1) → Site 0 0
  inBox : ∀ k, d ≤ k → k ≤ hi →
    offset k ∈ offsetBox (pathRadius s.L 0 0 R i (s.J-k.val))
  parent : ∀ l ∈ stepsIn s d hi, ∀ x : Anchor s,
    (s.grid hs true l).index (placeAt l.castSucc x (offset l.castSucc)) =
      placeAt l.succ x (offset l.succ)

/-- A branch ending in a specified target site has no gain factors. -/
def Branch.single {i R : ℕ} {hi : Fin (s.J+1)} (a : Site 0 0)
    (ha : a ∈ offsetBox (pathRadius s.L 0 0 R i (s.J-hi.val))) : Branch s hs i R hi hi where
  offset := fun _ => a
  inBox := fun _ hk hhi => (le_antisymm hhi hk).symm ▸ ha
  parent l hl := (not_le.mpr l.castSucc_lt_succ ((mem_steps.mp hl).2.trans
    (mem_steps.mp hl).1)).elim

open Classical in
/-- Extend a branch down one step by the given child offset. -/
noncomputable def Branch.extend {i R : ℕ} {hi : Fin (s.J+1)} {l : Fin s.J} (hhi : l.succ ≤ hi)
    (b : Branch s hs i R hi l.succ) (a : Site 0 0)
    (ha : a ∈ offsetBox (pathRadius s.L 0 0 R i (s.J-l.castSucc.val)))
    (hindex : ∀ x : Anchor s, (s.grid hs true l).index (placeAt l.castSucc x a) =
      placeAt l.succ x (b.offset l.succ)) :
    Branch s hs i R hi l.castSucc where
  offset := Function.update b.offset l.castSucc a
  inBox k hk hu := by
    by_cases he : k = l.castSucc
    · subst k; simpa only [Function.update_self] using ha
    · rw [Function.update_of_ne he]
      exact b.inBox k (Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_ne hk (Ne.symm he))) hu
  parent k hk x := by
    rw [stepsIn_castSucc l hi hhi, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · rw [Function.update_self, Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne']
      exact hindex x
    · obtain ⟨hf, _⟩ := mem_steps.mp hk
      have hne : l.castSucc < k.castSucc := l.castSucc_lt_succ.trans_le hf
      rw [Function.update_of_ne hne.ne',
        Function.update_of_ne (hne.trans k.castSucc_lt_succ).ne']
      exact b.parent k hk x

/-- The geometric mean of paired gain products along a branch. -/
@[expose] noncomputable def pairedGain (φ : ℝ → ℝ) (lo hi : Fin (s.J+1))
    (b : Fin (s.J+1) → Site 0 0) (x : Anchor s) (ω : DescentSample D) : ℝ≥0∞ :=
  firstGain φ (stepsIn s lo hi) (fun d => placeAt d x (b d)) ω ^ (1/2 : ℝ) *
    secondGain φ (stepsIn s lo hi) (fun d => placeAt d x (b d)) ω ^ (1/2 : ℝ)

theorem measurable_pairedGain (φ : ℝ → ℝ) (lo hi : Fin (s.J+1))
    (b : Fin (s.J+1) → Site 0 0) (x : Anchor s) :
    Measurable (pairedGain (D := D) φ lo hi b x) :=
  ((measurable_firstGain _ _ _).pow_const _).mul ((measurable_secondGain _ _ _).pow_const _)

open Classical in
theorem pairedGain_update (φ : ℝ → ℝ) {hi : Fin (s.J+1)} {l : Fin s.J} (hhi : l.succ ≤ hi)
    (b : Fin (s.J+1) → Site 0 0) (a : Site 0 0) (x : Anchor s) (ω : DescentSample D) :
    pairedGain φ l.castSucc hi (Function.update b l.castSucc a) x ω =
      pairedGain φ l.succ hi b x ω *
        ENNReal.ofReal (Real.sqrt
          (gain (s.grid hs true l) φ (ω.1 l.castSucc).1 (placeAt l.succ x (b l.succ)) *
           gain (s.grid hs true l) φ (ω.1 l.castSucc).2 (placeAt l.succ x (b l.succ)))) := by
  have he (k : Fin s.J) (hk : k ∈ stepsIn s l.succ hi) : k.succ ≠ l.castSucc :=
    (l.castSucc_lt_succ.trans ((mem_steps.mp hk).1.trans_lt k.castSucc_lt_succ)).ne'
  unfold pairedGain firstGain secondGain
  rw [stepsIn_castSucc l hi hhi, Finset.prod_insert (notMem_stepsIn_succ _ _),
    Finset.prod_insert (notMem_stepsIn_succ _ _)]
  dsimp only
  simp only [Function.update_of_ne l.castSucc_lt_succ.ne']
  have e₁ : ∏ k ∈ stepsIn s l.succ hi, ENNReal.ofReal (gain (s.grid hs true k) φ
        (ω.1 k.castSucc).1 (placeAt k.succ x (Function.update b l.castSucc a k.succ))) =
      ∏ k ∈ stepsIn s l.succ hi, ENNReal.ofReal (gain (s.grid hs true k) φ
        (ω.1 k.castSucc).1 (placeAt k.succ x (b k.succ))) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (he k hk)]
  have e₂ : ∏ k ∈ stepsIn s l.succ hi, ENNReal.ofReal (gain (s.grid hs true k) φ
        (ω.1 k.castSucc).2 (placeAt k.succ x (Function.update b l.castSucc a k.succ))) =
      ∏ k ∈ stepsIn s l.succ hi, ENNReal.ofReal (gain (s.grid hs true k) φ
        (ω.1 k.castSucc).2 (placeAt k.succ x (b k.succ))) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (he k hk)]
  rw [e₁, e₂]
  have hroot (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ENNReal.ofReal (Real.sqrt (u*v)) =
        ENNReal.ofReal u ^ (1/2 : ℝ) * ENNReal.ofReal v ^ (1/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hu hv) (by norm_num),
      ENNReal.ofReal_mul hu, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hroot' := hroot
    (gain (s.grid hs true l) φ (ω.1 l.castSucc).1 (placeAt l.succ x (b l.succ)))
    (gain (s.grid hs true l) φ (ω.1 l.castSucc).2 (placeAt l.succ x (b l.succ)))
    (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))
  rw [hroot']
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  ac_rfl

variable {G : Finset (Anchor s)}

/-- Mean chord at the end of a branch multiplied by the gains already traversed. -/
@[expose] noncomputable def branchValue (Q : G → Measure (DescentSample D)) (φ : ℝ → ℝ)
    {i R : ℕ} {hi d : Fin (s.J+1)} (b : Branch s hs i R hi d) : ℝ≥0∞ :=
  average Q fun x ω => pairedGain φ d hi b.offset x.val ω *
    chordAt ω d (placeAt d x.val (b.offset d))

/-- The second-moment bound for the fault contribution at one step. -/
theorem fault_secondMoment (Q : G → Measure (DescentSample D)) (l : Fin s.J)
    (a : Site 0 0) {F : ℝ≥0∞}
    (hfail : (∑ x : G, Q x (touchesFailure D l (placeAt l.succ x.val a))) /
      (G.card : ℝ≥0∞) ≤ F) :
    average Q (fun x ω => ((touchesFailure D l (placeAt l.succ x.val a)).indicator
      (fun _ => 2) ω)^2) ≤ 4*F := by
  let S := fun x : G => touchesFailure D l (placeAt l.succ x.val a)
  have he (x : G) (ω : DescentSample D) :
      ((S x).indicator (fun _ => (2 : ℝ≥0∞)) ω)^2 = 4 * (S x).indicator 1 ω := by
    by_cases h : ω ∈ S x <;> norm_num [h]
  have hf (x : G) : Measurable ((S x).indicator (1 : DescentSample D → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_touchesFailure _ _)
  change average Q (fun x ω => ((S x).indicator (fun _ => 2) ω)^2) ≤ _
  simp only [he]
  rw [average_mul_const Q _ _ hf]
  exact mul_le_mul_right (by
    simpa only [average, lintegral_indicator_one (measurableSet_touchesFailure _ _),
      Fintype.card_coe, S] using hfail) _

open Classical in
private theorem branch_step {r : Cal.Rules} (hCI : r.ChainInput D) (hL : 10 ≤ s.L)
    (hφ : IsBump r.φ) {C : ℝ} {P : ℕ}
    (Q : G → Measure (DescentSample D)) (x₀ : Anchor s)
    {i R : ℕ} {hi : Fin (s.J+1)} {l : Fin s.J} (hh : l.succ ≤ hi)
    (hi' : i ≤ s.J-l.succ.val) (b : Branch s hs i R hi l.succ)
    (hrec : ∀ x : G, ∀ᵐ ω ∂Q x, Recurrence r.φ C P ω l)
    (U F : ℝ≥0∞)
    (hg₁ : average Q (fun x ω => (firstGain r.φ (stepsIn s l.succ hi)
      (fun d => placeAt d x.val (b.offset d)) ω)^2) ≤ U^2)
    (hg₂ : average Q (fun x ω => (secondGain r.φ (stepsIn s l.succ hi)
      (fun d => placeAt d x.val (b.offset d)) ω)^2) ≤ U^2)
    (hfail : (∑ x : G, Q x (touchesFailure D l (placeAt l.succ x.val (b.offset l.succ)))) /
      (G.card : ℝ≥0∞) ≤ F) [Nonempty G] :
    ∃ (m : ℕ) (w : Fin m → ℝ≥0∞) (z : Fin m → Branch s hs i R hi l.castSucc),
      (∑ j, w j) ≤ 1 ∧ branchValue Q r.φ b ≤
        U * (2*F^(1/2 : ℝ)) + ∑ j, w j * branchValue Q r.φ (z j) := by
  let d := l.succ
  let a := b.offset d
  obtain ⟨m, c, w, hc, hw, hindex, hchildren⟩ :=
    aligned_children hCI hL hφ l i R hi' x₀ a (b.inBox d le_rfl hh)
  let z := fun j => b.extend hh (c j) (hc j) (fun x => hindex x j)
  refine ⟨m, w, z, hw, ?_⟩
  let f : G → DescentSample D → ℝ≥0∞ := fun x ω =>
    (touchesFailure D l (placeAt d x.val a)).indicator (fun _ => 2) ω
  let g := fun (x : G) => pairedGain (D := D) r.φ d hi b.offset x.val
  let v := fun (j : Fin m) (x : G) (ω : DescentSample D) =>
    pairedGain r.φ l.castSucc hi (z j).offset x.val ω *
      chordAt ω l.castSucc (placeAt l.castSucc x.val (c j))
  have hv (j : Fin m) (x : G) : Measurable (v j x) :=
    (measurable_pairedGain _ _ _ _ _).mul (PathSumAsm.measurable_chordAt _ _)
  have hfm (x : G) : Measurable (f x) := by
    dsimp only [f]
    exact measurable_const.indicator (measurableSet_touchesFailure _ _)
  have hgf (x : G) : Measurable fun ω => g x ω * f x ω :=
    (measurable_pairedGain _ _ _ _ _).mul (hfm x)
  have hrew : ∀ j, average Q (v j) = branchValue Q r.φ (z j) := by
    intro j
    have hself : (z j).offset l.castSucc = c j := Function.update_self ..
    simp only [branchValue, v, hself]
  have hf : average Q (fun x ω => g x ω * f x ω) ≤ U * (2*F^(1/2 : ℝ)) := by
    apply average_mul_sqrt_mul_le Q f _ _
      hfm (fun x => measurable_firstGain _ _ _) (fun x => measurable_secondGain _ _ _)
      _ _ ?_ hg₁ hg₂
    have h := fault_secondMoment Q l a hfail
    have hsq : (F^(1/2 : ℝ))^2 = F := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    simpa only [mul_pow, hsq, show (2 : ℝ≥0∞)^2 = 4 by norm_num] using h
  calc
    branchValue Q r.φ b ≤ average Q (fun x ω => g x ω * f x ω + ∑ j, w j * v j x ω) := by
      refine average_mono fun x => (hrec x).mono fun ω hω => ?_
      have hh' := linear_recurrence hω (placeAt d x.val a)
      rw [hchildren x.val (chordAt ω l.castSucc)] at hh'
      refine (mul_le_mul_right hh' (g x ω)).trans_eq ?_
      rw [mul_add, ← mul_assoc, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv' := pairedGain_update r.φ hh b.offset (c j) x.val ω
      change _ = w j * (pairedGain r.φ l.castSucc hi (z j).offset x.val ω *
        chordAt ω l.castSucc (placeAt l.castSucc x.val (c j)))
      rw [show (z j).offset = Function.update b.offset l.castSucc (c j) from rfl, hv']
      dsimp only [d, a, g]
      ac_rfl
    _ ≤ _ := by
      rw [average_add Q _ _ hgf, average_sum Q Finset.univ (fun j x ω => w j * v j x ω) (fun j x =>
        measurable_const.mul (hv j x))]
      simp only [average_mul_const Q _ _ (hv _), hrew]
      exact add_le_add hf le_rfl

/-- Iterating the chord estimate with gain moments and singleton failure probabilities. -/
theorem chord_bound_of_moments {r : Cal.Rules} (hCI : r.ChainInput D) (hL : 10 ≤ s.L)
    (hφ : IsBump r.φ) {C : ℝ} {P : ℕ} (Q : G → Measure (DescentSample D))
    [Nonempty G] (x₀ : Anchor s) {i R : ℕ} {lo hi : Fin (s.J+1)}
    (hd : i = s.J-hi.val) (hlo : lo ≤ hi) (U : Fin (s.J+1) → ℝ≥0∞)
    (F : Fin s.J → ℝ≥0∞) (A : ℝ≥0∞)
    (hrec : ∀ x : G, ∀ᵐ ω ∂Q x, ∀ l ∈ stepsIn s lo hi, Recurrence r.φ C P ω l)
    (hg : ∀ d, lo ≤ d → d ≤ hi → ∀ b : Branch s hs i R hi d,
      (average Q (fun x ω => (firstGain r.φ (stepsIn s d hi)
        (fun j => placeAt j x.val (b.offset j)) ω)^2) ≤ (U d)^2) ∧
      (average Q (fun x ω => (secondGain r.φ (stepsIn s d hi)
        (fun j => placeAt j x.val (b.offset j)) ω)^2) ≤ (U d)^2))
    (hf : ∀ l ∈ stepsIn s lo hi, ∀ a ∈ offsetBox (pathRadius s.L 0 0 R i (s.J-l.succ.val)),
      (∑ x : G, Q x (touchesFailure D l (placeAt l.succ x.val a))) /
        (G.card : ℝ≥0∞) ≤ F l)
    (hb : ∀ a ∈ offsetBox (pathRadius s.L 0 0 R i (s.J-lo.val)),
      average Q (fun x ω => (chordAt ω lo (placeAt lo x.val a))^2) ≤ A^2)
    (a : Site 0 0) (ha : a ∈ offsetBox R) :
    average Q (fun x ω => chordAt ω hi (placeAt hi x.val a)) ≤
      U lo * A + ∑ l ∈ stepsIn s lo hi, U l.succ * (2*(F l)^(1/2 : ℝ)) := by
  have hbase (b : Branch s hs i R hi lo) : branchValue Q r.φ b ≤ U lo * A := by
    obtain ⟨hg₁, hg₂⟩ := hg lo le_rfl hlo b
    exact average_mul_sqrt_mul_le Q _ _ _
      (fun x => PathSumAsm.measurable_chordAt lo (placeAt lo x.val (b.offset lo)))
      (fun _ => measurable_firstGain _ _ _) (fun _ => measurable_secondGain _ _ _)
      A (U lo) (hb _ (b.inBox lo le_rfl hlo)) hg₁ hg₂
  have hstep (l : Fin s.J) (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
      (b : Branch s hs i R hi l.succ) :=
    branch_step hCI hL hφ Q x₀ hh (hd ▸ Nat.sub_le_sub_left hh s.J) b
      (fun x => (hrec x).mono fun _ h => h l (mem_steps.mpr ⟨hl, hh⟩)) (U l.succ) (F l)
      (hg l.succ (hl.trans l.castSucc_lt_succ.le) hh b).1
      (hg l.succ (hl.trans l.castSucc_lt_succ.le) hh b).2
      (hf l (mem_steps.mpr ⟨hl, hh⟩) _ (b.inBox _ le_rfl hh))
  have hzero : a ∈ offsetBox (pathRadius s.L 0 0 R i (s.J-hi.val)) := by
    rwa [← hd, pathRadius, Nat.sub_self]
  have h := bound_of_weighted_steps (X := Branch s hs i R hi) hlo (fun _ b => branchValue Q r.φ b)
    (fun l => U l.succ * (2*(F l)^(1/2 : ℝ))) (U lo * A) hbase hstep (Branch.single a hzero)
  simp only [branchValue, pairedGain, firstGain, secondGain, TiltPathExpand.steps_self,
    Finset.prod_empty, ENNReal.one_rpow, one_mul, Branch.single] at h
  exact h

end SigmaModel.TiltIntermediate
