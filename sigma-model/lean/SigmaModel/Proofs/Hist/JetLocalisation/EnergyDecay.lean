module

public import SigmaModel.Proofs.Hist.Insertion.Energy
import all SigmaModel.Proofs.Hist.Insertion.Energy
import SigmaModel.Proofs.Hist.Insertion.Affine
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Hist.WordCount.Lattice

/-!
# Spatial decay of energy jets through inverse histories

For separation in `HistoryJetLocalisation`, P2:L2232–2235 and P2:L2278–2280.
The chain rule and the single-block estimates use this repository's
`Proofs/Hist/Insertion/Energy.lean`.
-/

public section

open Filter Set SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryInsertionSmallness
open scoped Topology Nat

namespace SigmaModel.HistoryJetLocalisation

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

private noncomputable def partitionDirections {m : ℕ} (l : List (Attempt d.rules))
    (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (c : OrderedFinpartition m) :
    Fin c.length → (X ⊕ Y → Amb n) := fun j =>
  iteratedFDeriv ℝ (c.partSize j) (blockwiseComp l) (fun z => (joinState r z : Amb n))
    (fun i => Pi.single (I (c.emb j i)) (v (c.emb j i)))

private theorem partitionDirections_props {m N : ℕ} {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (hm9 : m ≤ 9) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hN : ∀ i, (l.filter (keep d (d.blockOf (I i)))).length ≤ N) (c : OrderedFinpartition m) :
    let w := partitionDirections l r I v c
    (∀ j z, w j z ≠ 0 → ∀ i, d.blockOf (I (c.emb j i)) = d.blockOf z) ∧
    ((∀ i, (I i).isRight) → ∀ j z, w j z ≠ 0 → z.isRight) ∧
    (∀ j z, ‖w j z‖ ≤ HistoryInsertionSmallness.growth C ^ (c.partSize j * N)) := by
  classical
  let x : X ⊕ Y → Amb n := fun z => (joinState r z : Amb n)
  let e : Fin m → X ⊕ Y → Amb n := fun i => Pi.single (I i) (v i)
  let w := partitionDirections l r I v c
  have hx := (base_data hd l r).1
  have hH := (blockwiseComp_smooth hs l).contDiffAt (isOpen_nonzero.mem_nhds hx)
  have hΛ := one_le_growth hd.positive.1
  have hΛ0 := zero_le_one.trans hΛ
  have hs9 : ∀ j, c.partSize j ≤ 9 := fun j => (c.partSize_le j).trans hm9
  have hcomp : ∀ j z, w j z = iteratedFDeriv ℝ (c.partSize j)
      (fun v => comp d (l.filter (keep d (d.blockOf z))) v z) x
        (fun i => e (c.emb j i)) := by
    intro j z
    exact component_jet (hH.of_le (WithTop.coe_le_coe.2 le_top)) _ z
  have hfs : ∀ j z, ContDiffOn ℝ (c.partSize j)
      (fun v => comp d (l.filter (keep d (d.blockOf z))) v z) (nonzero X Y n) := by
    intro j z
    exact (contDiffOn_pi.1 (comp_smooth hs _ (filter_isSome l _)) z).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hpatch : ∀ (S : X ⊕ Y → Prop) [DecidablePred S], ∀ u ∈ nonzero X Y n,
      (fun w => if S w then u w else x w) ∈ nonzero X Y n := by
    intro S _ u hu
    refine mem_nonzero.2 fun w => ?_
    split_ifs
    exacts [mem_nonzero.1 hu w, mem_nonzero.1 hx w]
  have hblock : ∀ j z, w j z ≠ 0 → ∀ i, d.blockOf (I (c.emb j i)) = d.blockOf z := by
    intro j z hne i
    by_contra hcon
    refine hne ?_
    rw [hcomp]
    refine HistoryAffine.iteratedFDeriv_eq_zero_of_unread isOpen_nonzero (hfs j z) hx
      (fun w => d.blockOf w = d.blockOf z) ?_ _ ⟨i, fun a ha => ?_⟩
    · filter_upwards [isOpen_nonzero.mem_nhds hx] with u hu
      exact comp_blockAgree d hd.blockMap _ hu (hpatch _ u hu) (o := d.blockOf z)
        (fun w hw => (ite_eq_left hw).symm) z rfl
    · exact Pi.single_eq_of_ne (fun h : a = I (c.emb j i) => hcon (h ▸ ha)) _
  have hfine : (∀ i, (I i).isRight) → ∀ j z, w j z ≠ 0 → z.isRight := by
    intro hR j z hne
    obtain x0 | y0 := z
    swap
    · rfl
    refine absurd ?_ hne
    rw [hcomp]
    have hpos := c.partSize_pos j
    refine HistoryAffine.iteratedFDeriv_eq_zero_of_unread isOpen_nonzero (hfs j _) hx
      (fun w => w.isLeft = true) ?_ _ ⟨⟨0, hpos⟩, fun a ha => ?_⟩
    · filter_upwards [isOpen_nonzero.mem_nhds hx] with u hu
      exact comp_fine d _ hu (hpatch _ u hu) (fun _ => (ite_eq_left rfl).symm) x0
    · refine Pi.single_eq_of_ne (fun h : a = I (c.emb j ⟨0, hpos⟩) => ?_) _
      have h' := hR (c.emb j ⟨0, hpos⟩)
      rw [← h] at h'
      cases a <;> simp at ha h'
  have hnorm : ∀ j z, ‖w j z‖ ≤ HistoryInsertionSmallness.growth C ^ (c.partSize j * N) := by
    intro j z
    rcases eq_or_ne (w j z) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact pow_nonneg hΛ0 _
    have hlen : (l.filter (keep d (d.blockOf z))).length ≤ N := by
      rw [← hblock j z h0 ⟨0, c.partSize_pos j⟩]
      exact hN _
    have hpos : 1 ≤ c.partSize j := c.partSize_pos j
    have hcs : ContDiffAt ℝ (c.partSize j) (comp d (l.filter (keep d (d.blockOf z)))) x :=
      ((comp_smooth hs _ (filter_isSome l _)).contDiffAt
        (isOpen_nonzero.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    rw [hcomp, ← component_jet hcs]
    refine (norm_le_pi_norm _ _).trans ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
    have h1 := comp_jet hd hs _ (filter_isSome l (d.blockOf z)) (joinState r) hpos (hs9 j)
    have h2 : ∏ i, ‖e (c.emb j i)‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => by
        exact (Pi.norm_single _).le.trans (hv _)
    refine (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (pow_nonneg hΛ0 _)).trans ?_
    rw [mul_one]
    exact pow_le_pow_right₀ hΛ (Nat.mul_le_mul_left _ hlen)

  exact ⟨hblock, hfine, hnorm⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem partition_diameter {m : ℕ} {c : OrderedFinpartition m} {I : Fin m → X ⊕ Y}
    {z : Fin c.length → X ⊕ Y} (hm : 1 ≤ m)
    (hblock : ∀ j i, d.blockOf (I (c.emb j i)) = d.blockOf (z j)) :
    diameter (d.blockOf ∘ z) = diameter (d.blockOf ∘ I) := by
  have hcover (i : Fin m) : ∃ j : Fin c.length, ∃ k : Fin (c.partSize j), c.emb j k = i := by
    let a := c.equivSigma.symm i
    exact ⟨a.1, a.2, c.equivSigma.apply_symm_apply i⟩
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin c.length) := ⟨⟨0, c.length_pos hm⟩⟩
  apply le_antisymm
  · conv_lhs => unfold diameter
    refine ciSup_le fun j => ciSup_le fun k => ?_
    rw [Function.comp_apply, Function.comp_apply,
      ← hblock j ⟨0, c.partSize_pos j⟩, ← hblock k ⟨0, c.partSize_pos k⟩]
    exact CompactLocalCentres.siteDist_le_diameter (d.blockOf ∘ I) _ _
  · conv_lhs => unfold diameter
    refine ciSup_le fun i => ciSup_le fun k => ?_
    obtain ⟨j, j', rfl⟩ := hcover i
    obtain ⟨p, p', rfl⟩ := hcover k
    rw [Function.comp_apply, Function.comp_apply, hblock j j', hblock p p']
    exact CompactLocalCentres.siteDist_le_diameter (d.blockOf ∘ z) j p

/-- P2:L2232–2235: the chain rule bound for the undone energy. -/
theorem undone_jet_decay {C : ℝ} {P : ℕ} {c₀ cPath α : ℝ} {sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (l : List (Attempt d.rules))
    {r : State X Y n} (hr : undoList d l r ∈ d.chart) {m : ℕ} (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) {N : ℕ}
    (hN : ∀ i, (l.filter (keep d (d.blockOf (I i)))).length ≤ N) :
    |jointJet (fun r => d.energy (undoList d l r)) r I v| ≤
      chainConst C * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * diameter (d.blockOf ∘ I)) := by
  have hC : 1 ≤ C := hd.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hΛ := one_le_growth hC
  have hb : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
  have hm : 1 ≤ m := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  obtain ⟨hx, hHx⟩ := base_data hd l r
  set x : X ⊕ Y → Amb n := fun w => (joinState r w : Amb n) with hxdef
  set y : X ⊕ Y → Amb n := fun w => (joinState (undoList d l r) w : Amb n) with hydef
  set e : Fin m → X ⊕ Y → Amb n := fun i => Pi.single (I i) (v i) with he
  set E := normalizedExtension (d.energy ∘ splitState) with hE
  set H := blockwiseComp l with hHdef
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) H x :=
    (blockwiseComp_smooth hs l).contDiffAt (isOpen_nonzero.mem_nhds hx)
  have hEy : ContDiffAt ℝ (⊤ : ℕ∞) E y := energy_smoothAt hd hr
  have hmt : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hjet : jointJet (fun r => d.energy (undoList d l r)) r I v =
      iteratedFDeriv ℝ m (E ∘ H) x e := by
    have h : normalizedExtension ((fun r => d.energy (undoList d l r)) ∘ splitState)
        =ᶠ[𝓝 x] E ∘ H := by
      filter_upwards [isOpen_nonzero.mem_nhds hx] with w hw
      exact undone_ext hd l hw
    change iteratedFDeriv ℝ m (normalizedExtension
      ((fun r => d.energy (undoList d l r)) ∘ splitState)) x e = _
    rw [(h.iteratedFDeriv ℝ m).eq_of_nhds]
  rw [← hHx] at hEy
  rw [hjet, iteratedFDeriv_comp hEy hH hmt]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply]
  have hterm : ∀ c : OrderedFinpartition m,
      ‖(ftaylorSeries ℝ E (H x)).compAlongOrderedFinpartition (ftaylorSeries ℝ H x) c e‖ ≤
        C ^ 10 * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
          Real.exp (-α * diameter (d.blockOf ∘ I)) := by
    intro c
    set w : Fin c.length → X ⊕ Y → Amb n := fun j =>
      iteratedFDeriv ℝ (c.partSize j) H x (fun i => e (c.emb j i)) with hw
    change ‖iteratedFDeriv ℝ c.length E (H x) w‖ ≤ _
    rw [hHx]
    obtain ⟨hblock, hfine, hnorm⟩ := partitionDirections_props hd hs l r I v hm9 hv hN c
    set A : Fin c.length → Finset (X ⊕ Y) := fun j => Finset.univ.filter fun z =>
      d.blockOf z = d.blockOf (I (c.emb j ⟨0, c.partSize_pos j⟩)) with hA
    have hsupp : ∀ j z, z ∉ A j → w j z = 0 := by
      intro j z hz
      by_contra hne
      exact hz (by rw [hA]; simpa using (hblock j z hne _).symm)
    rw [HistoryAffine.multilinear_eq_sum_single _ A w hsupp]
    set M := iteratedFDeriv ℝ c.length E y with hM
    have hsum : ∑ j, c.partSize j = m := by
      have h := Fintype.card_congr c.equivSigma
      simpa [Fintype.card_sigma] using h
    have hsingle : ∀ z : Fin c.length → X ⊕ Y,
        ‖M fun j => Pi.single (z j) (w j (z j))‖ ≤
          (C * d.b ^ P * Real.exp (-α * diameter (d.blockOf ∘ I))) *
            HistoryInsertionSmallness.growth C ^ (m * N) := by
      intro z
      have hrhs : 0 ≤ (C * d.b ^ P * Real.exp (-α * diameter (d.blockOf ∘ I))) *
          HistoryInsertionSmallness.growth C ^ (m * N) :=
        by positivity
      by_cases h0 : ∃ j, w j (z j) = 0
      · obtain ⟨j, hj⟩ := h0
        rw [M.map_coord_zero j (by rw [hj, Pi.single_zero]), norm_zero]
        exact hrhs
      push Not at h0
      have hadm : admissibleJet z := by
        refine ⟨c.length_pos (by omega), ?_⟩
        have hlm : c.length ≤ m := c.length_le
        by_cases h8 : c.length ≤ 8
        · exact Or.inl h8
        refine Or.inr ⟨by omega, fun j => ?_⟩
        rcases hI.2 with h | h
        · omega
        · exact hfine h.2 j _ (h0 j)
      have hunit : ∀ u : Fin c.length → Amb n, (∀ i, ‖u i‖ ≤ 1) →
          ‖M fun j => Pi.single (z j) (u j)‖ ≤ C * d.b ^ P *
            Real.exp (-α * diameter (d.blockOf ∘ I)) := by
        intro u hu
        rw [← partition_diameter hm (fun j => hblock j (z j) (h0 j))]
        exact hi.bounds _ hr c.length z u hadm hu
      refine (norm_single_le M z hunit _).trans
        (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ C * d.b ^ P *
          Real.exp (-α * diameter (d.blockOf ∘ I)) by positivity))
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hnorm j _).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hsingle z).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    have hcard : ((∏ j, (A j).card : ℕ) : ℝ) ≤ C ^ 9 := by
      rw [Nat.cast_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        fun j _ => hd.blockSize _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ hC (c.length_le.trans hm9)
    have h10 : C ^ 10 * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * diameter (d.blockOf ∘ I)) =
        C ^ 9 * ((C * d.b ^ P * Real.exp (-α * diameter (d.blockOf ∘ I))) *
          HistoryInsertionSmallness.growth C ^ (9 * N)) := by ring
    rw [h10]
    refine mul_le_mul hcard (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hΛ (Nat.mul_le_mul_right _ hm9)) (by positivity))
      (by positivity) (pow_nonneg hC0 _)
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, chainConst]
  have h1 : (Fintype.card (OrderedFinpartition m) : ℝ) ≤
      ∑ k ∈ Finset.range 10, (Fintype.card (OrderedFinpartition k) : ℝ) :=
    Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (by omega))
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  ring


private theorem partitionDirections_congr {m : ℕ} {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (l l' : List (Attempt d.rules)) (r r' : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) (hm9 : m ≤ 9) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hbase : d.Agree (jetSites d I Finset.univ) r r')
    (hfilter : ∀ i, l.filter (keep d (d.blockOf (I i))) =
      l'.filter (keep d (d.blockOf (I i)))) (c : OrderedFinpartition m) :
    partitionDirections l r I v c = partitionDirections l' r' I v c := by
  classical
  let x : X ⊕ Y → Amb n := fun z => (joinState r z : Amb n)
  let x' : X ⊕ Y → Amb n := fun z => (joinState r' z : Amb n)
  let H := blockwiseComp l
  let H' := blockwiseComp l'
  have hx := (base_data hd l r).1
  have hx' := (base_data hd l' r').1
  have hH := (blockwiseComp_smooth hs l).contDiffAt (isOpen_nonzero.mem_nhds hx)
  have hH' := (blockwiseComp_smooth hs l').contDiffAt (isOpen_nonzero.mem_nhds hx')
  funext j z
  by_cases hseen : ∃ i, d.blockOf (I i) = d.blockOf z
  · obtain ⟨i, hi⟩ := hseen
    have hl : l.filter (keep d (d.blockOf z)) = l'.filter (keep d (d.blockOf z)) := by
      rw [← hi, hfilter i]
    let T : (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n) := fun u => u + (x' - x)
    have ht : T x = x' := by dsimp [T]; abel
    have ht' : ∀ᶠ u in 𝓝 x, T u ∈ nonzero X Y n := by
      have hc : Continuous T := continuous_id.add continuous_const
      exact hc.continuousAt.preimage_mem_nhds (ht ▸ isOpen_nonzero.mem_nhds hx')
    have he : (fun u => H u z) =ᶠ[𝓝 x] fun u => H' (u + (x' - x)) z := by
      filter_upwards [isOpen_nonzero.mem_nhds hx, ht'] with u hu hu'
      change comp d (l.filter (keep d (d.blockOf z))) u z =
        comp d (l'.filter (keep d (d.blockOf z))) (T u) z
      rw [hl]
      apply comp_blockAgree d hd.blockMap _ hu hu' (o := d.blockOf z) _ z rfl
      intro a ha
      have hmem : d.blockOf a ∈ jetSites d I Finset.univ := by
        rw [ha, ← hi]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have huv : x a = x' a := congrArg Subtype.val (hbase a hmem)
      simp [T, huv]
    change (iteratedFDeriv ℝ (c.partSize j) H x _) z =
      (iteratedFDeriv ℝ (c.partSize j) H' x' _) z
    rw [component_jet (hH.of_le (WithTop.coe_le_coe.2 le_top)),
      component_jet (hH'.of_le (WithTop.coe_le_coe.2 le_top)),
      (he.iteratedFDeriv ℝ _).eq_of_nhds,
      iteratedFDeriv_comp_add_right (f := fun u => H' u z)]
    have hxT : x + (x' - x) = x' := ht
    rw [hxT]
  · obtain ⟨h₁, _, _⟩ := partitionDirections_props hd hs l r I v hm9 hv
      (N := l.length) (fun _ => List.length_filter_le _ _) c
    obtain ⟨h₂, _, _⟩ := partitionDirections_props hd hs l' r' I v hm9 hv
      (N := l'.length) (fun _ => List.length_filter_le _ _) c
    have hz : partitionDirections l r I v c j z = 0 := by
      by_contra h
      exact hseen ⟨_, h₁ j z h ⟨0, c.partSize_pos j⟩⟩
    have hz' : partitionDirections l' r' I v c j z = 0 := by
      by_contra h
      exact hseen ⟨_, h₂ j z h ⟨0, c.partSize_pos j⟩⟩
    exact hz.trans hz'.symm

private theorem undoneJet_eq_sum {m : ℕ} {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (l : List (Attempt d.rules)) (r : State X Y n) (hr : undoList d l r ∈ d.chart)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) :
    jointJet (fun r => d.energy (undoList d l r)) r I v =
      ∑ c : OrderedFinpartition m,
        iteratedFDeriv ℝ c.length (normalizedExtension (d.energy ∘ splitState))
          (fun z => (joinState (undoList d l r) z : Amb n)) (partitionDirections l r I v c) := by
  obtain ⟨hx, hHx⟩ := base_data hd l r
  let x : X ⊕ Y → Amb n := fun w => (joinState r w : Amb n)
  let e : Fin m → X ⊕ Y → Amb n := fun i => Pi.single (I i) (v i)
  let E := normalizedExtension (d.energy ∘ splitState)
  let H := blockwiseComp l
  have hH := (blockwiseComp_smooth hs l).contDiffAt (isOpen_nonzero.mem_nhds hx)
  have hEy := energy_smoothAt hd hr
  rw [← hHx] at hEy
  have hmt : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 le_top
  have hjet : jointJet (fun r => d.energy (undoList d l r)) r I v =
      iteratedFDeriv ℝ m (E ∘ H) x e := by
    have h : normalizedExtension ((fun r => d.energy (undoList d l r)) ∘ splitState)
        =ᶠ[𝓝 x] E ∘ H := by
      filter_upwards [isOpen_nonzero.mem_nhds hx] with w hw
      exact undone_ext hd l hw
    change iteratedFDeriv ℝ m (normalizedExtension
      ((fun r => d.energy (undoList d l r)) ∘ splitState)) x e = _
    rw [(h.iteratedFDeriv ℝ m).eq_of_nhds]
  rw [hjet, iteratedFDeriv_comp hEy hH hmt]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  change iteratedFDeriv ℝ c.length E (H x) (partitionDirections l r I v c) = _
  have hxy : H x = fun z => (joinState (undoList d l r) z : Amb n) := hHx
  rw [hxy]

/-- P2:L2260–2263: matched differentiated blocks use the same inverse-map jets. -/
theorem undone_jet_agreement {m N s : ℕ} {C c₀ cPath α : ℝ} {P sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (l l' : List (Attempt d.rules))
    {r r' : State X Y n} (hr : undoList d l r ∈ d.chart) (hr' : undoList d l' r' ∈ d.chart)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hN : ∀ i, (l.filter (keep d (d.blockOf (I i)))).length ≤ N)
    (hbase : d.Agree (jetSites d I Finset.univ) r r')
    (hfilter : ∀ i, l.filter (keep d (d.blockOf (I i))) =
      l'.filter (keep d (d.blockOf (I i))))
    (hagr : d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (2 * s))
      (undoList d l r) (undoList d l' r')) :
    |jointJet (fun r => d.energy (undoList d l r)) r I v -
      jointJet (fun r => d.energy (undoList d l' r)) r' I v| ≤
      chainConst C * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * s) := by
  classical
  have hC := hd.positive.1
  have hC0 := zero_le_one.trans hC
  have hb := zero_le_one.trans hd.positive.2.1
  have hΛ := one_le_growth hC
  have hm := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  let E := normalizedExtension (d.energy ∘ splitState)
  let y : X ⊕ Y → Amb n := fun z => (joinState (undoList d l r) z : Amb n)
  let y' : X ⊕ Y → Amb n := fun z => (joinState (undoList d l' r') z : Amb n)
  have hw (c : OrderedFinpartition m) := partitionDirections_congr hd hs l l' r r' I v
    hm9 hv hbase hfilter c
  rw [undoneJet_eq_sum hd hs l r hr, undoneJet_eq_sum hd hs l' r' hr',
    ← Finset.sum_sub_distrib]
  simp only [← hw, ← sub_apply]
  change |∑ c : OrderedFinpartition m,
    (iteratedFDeriv ℝ c.length E y - iteratedFDeriv ℝ c.length E y')
      (partitionDirections l r I v c)| ≤ _
  have hterm (c : OrderedFinpartition m) :
      ‖(iteratedFDeriv ℝ c.length E y - iteratedFDeriv ℝ c.length E y')
        (partitionDirections l r I v c)‖ ≤
      C ^ 10 * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * s) := by
    let w := partitionDirections l r I v c
    obtain ⟨hblock, hfine, hnorm⟩ := partitionDirections_props hd hs l r I v hm9 hv hN c
    change ‖(iteratedFDeriv ℝ c.length E y - iteratedFDeriv ℝ c.length E y') w‖ ≤ _
    set A : Fin c.length → Finset (X ⊕ Y) := fun j => Finset.univ.filter fun z =>
      d.blockOf z = d.blockOf (I (c.emb j ⟨0, c.partSize_pos j⟩)) with hA
    have hsupp : ∀ j z, z ∉ A j → w j z = 0 := by
      intro j z hz
      by_contra hne
      exact hz (by rw [hA]; simpa using (hblock j z hne _).symm)
    rw [HistoryAffine.multilinear_eq_sum_single _ A w hsupp]
    set M := iteratedFDeriv ℝ c.length E y - iteratedFDeriv ℝ c.length E y' with hM
    have hsum : ∑ j, c.partSize j = m := by
      have h := Fintype.card_congr c.equivSigma
      simpa [Fintype.card_sigma] using h
    have hsingle : ∀ z : Fin c.length → X ⊕ Y,
        ‖M fun j => Pi.single (z j) (w j (z j))‖ ≤ (C * d.b ^ P * Real.exp (-α * s)) * HistoryInsertionSmallness.growth C ^ (m * N) := by
      intro z
      have hrhs : 0 ≤ (C * d.b ^ P * Real.exp (-α * s)) * HistoryInsertionSmallness.growth C ^ (m * N) :=
        by positivity
      by_cases h0 : ∃ j, w j (z j) = 0
      · obtain ⟨j, hj⟩ := h0
        rw [M.map_coord_zero j (by rw [hj, Pi.single_zero]), norm_zero]
        exact hrhs
      push Not at h0
      have hadm : admissibleJet z := by
        refine ⟨c.length_pos (by omega), ?_⟩
        have hlm : c.length ≤ m := c.length_le
        by_cases h8 : c.length ≤ 8
        · exact Or.inl h8
        refine Or.inr ⟨by omega, fun j => ?_⟩
        rcases hI.2 with h | h
        · omega
        · exact hfine h.2 j _ (h0 j)
      have hunit : ∀ u : Fin c.length → Amb n, (∀ i, ‖u i‖ ≤ 1) →
          ‖M fun j => Pi.single (z j) (u j)‖ ≤ C * d.b ^ P *
            Real.exp (-α * s) := by
        intro u hu
        have hsites : ∀ j, d.blockOf (z j) ∈ jetSites d I Finset.univ := by
          intro j
          rw [← hblock j (z j) (h0 j) ⟨0, c.partSize_pos j⟩]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hball : d.Agree (ball (d.blockOf (z ⟨0, c.length_pos hm⟩)) s)
            (undoList d l r) (undoList d l' r') := by
          intro a ha
          apply hagr
          let j : Fin c.length := ⟨0, c.length_pos hm⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hsites j, ?_⟩
          rw [SquareTorus.siteDist_comm]
          exact HistoryWordCount.siteDist_le_of_mem_ball ha
        refine hi.jetAgreement _ hr _ hr' c.length z u hadm hu ⟨0, c.length_pos hm⟩ s ?_ hball
        intro a ha
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
        have hm' : d.blockOf a ∈ jetSites d I Finset.univ := hj ▸ hsites j
        exact hagr a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hm', by simp [siteDist]⟩)
      refine (norm_single_le M z hunit _).trans
        (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ C * d.b ^ P *
          Real.exp (-α * s) by positivity))
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hnorm j _).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hsingle z).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    have hcard : ((∏ j, (A j).card : ℕ) : ℝ) ≤ C ^ 9 := by
      rw [Nat.cast_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        fun j _ => hd.blockSize _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ hC (c.length_le.trans hm9)
    have h10 : C ^ 10 * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) * Real.exp (-α * s) =
        C ^ 9 * ((C * d.b ^ P * Real.exp (-α * s)) * HistoryInsertionSmallness.growth C ^ (9 * N)) := by ring
    rw [h10]
    refine mul_le_mul hcard (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hΛ (Nat.mul_le_mul_right _ hm9)) (by positivity))
      (by positivity) (pow_nonneg hC0 _)
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, chainConst]
  have h1 : (Fintype.card (OrderedFinpartition m) : ℝ) ≤
      ∑ k ∈ Finset.range 10, (Fintype.card (OrderedFinpartition k) : ℝ) :=
    Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (by omega))
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  ring



end SigmaModel.HistoryJetLocalisation

