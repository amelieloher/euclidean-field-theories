module

public import SigmaModel.Statements.Stiff.HistoryInput
public import SigmaModel.Proofs.Stiff.HistoryInput.Local
public import SigmaModel.Proofs.Stiff.HistoryInput.Reference
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry

/-!
# The joint jets of the observation energy for `CompactHistoryInput`
(P2:L1968–1980, L2440–2463)

The jet is the sum of the reference jet, the bond jets and the block jets. Each
of the two local sums is bounded and supported at block distance at most one.
-/

public section

namespace SigmaModel.CompactHistoryInput

open Compact Hist

variable {n : ℕ} {g : Grid}

/-- The diameter of a set of places within mutual distance `k`. -/
theorem diameter_le_of {R m : ℕ} {I : Fin m → Site R R} {k : ℕ}
    (h : ∀ i j, siteDist (I i) (I j) ≤ k) : diameter I ≤ k :=
  ciSup_le' fun i => ciSup_le' fun j => h i j

/-- The sum of the bond jets. -/
@[expose] noncomputable def bondSum (t : Tests) (r : State g.X g.Y n) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) : ℝ :=
  ∑ e : Bond g.fine, iteratedFDeriv ℝ m (bondTerm t e) (coords r) (dirs I v)

/-- The sum of the block jets. -/
@[expose] noncomputable def blockSum (φ : ℝ → ℝ) (t : Tests) (r : State g.X g.Y n) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) : ℝ :=
  ∑ Y : g.Y, iteratedFDeriv ℝ m (blockTerm φ t Y) (coords r) (dirs I v)

/-- The reference jet: the incoming energy read through the fine spins. -/
@[expose] noncomputable def refPart (U : Config g.X n → ℝ) (r : State g.X g.Y n) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) : ℝ :=
  iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (r.1 x : Amb n))
    (fun j x => dirs I v j (Sum.inl x))

theorem jointJet_split (φ : ℝ → ℝ) (t : Tests) (U : Config g.X n → ℝ)
    (E : State g.X g.Y n → ℝ)
    (hE : ∀ r : State g.X g.Y n, r.1 ∈ chart t.τ → E r = g.Aincoming φ t U r)
    (hmean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, g.mean φ q Y ≠ 0)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ)))
    (r : State g.X g.Y n) (hr : r.1 ∈ chart t.τ) {m : ℕ} (I : Fin m → g.X ⊕ g.Y)
    (v : Fin m → Amb n) :
    jointJet E r I v = refPart U r I v + bondSum t r I v + blockSum φ t r I v := by
  have hm := natCast_le_smooth m
  let D : Set (State g.X g.Y n) := {r | r.1 ∈ chart t.τ}
  have hD : IsOpen D := (CompactLocalCentres.isOpen_chart t.τ).preimage continuous_fst
  have hsplit : Continuous (splitState : Config (g.X ⊕ g.Y) n → State g.X g.Y n) :=
    (continuous_pi fun x => continuous_apply _).prodMk (continuous_pi fun y => continuous_apply _)
  have hopen := CompactLocalCentres.isOpen_ambientChart (n := n) _ (hD.preimage hsplit)
  have hmem : coords r ∈ ambientChart (splitState ⁻¹' D) := by
    refine ⟨coords_ne r, ?_⟩
    have he : (fun z => unitSpin (coords r z) (coords_ne r z)) = joinState r :=
      funext fun z => CompactLocalCentres.unitSpin_coe _ _
    rw [he]; exact hr
  let P : (g.X ⊕ g.Y → Amb n) →L[ℝ] (g.X → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (Sum.inl x)
  have hfine : P (coords r) ∈ ambientChart (chart t.τ) := by
    refine ⟨fun x => coords_ne r (Sum.inl x), ?_⟩
    have he : (fun x => unitSpin (P (coords r) x) (coords_ne r (Sum.inl x))) = r.1 :=
      funext fun x => CompactLocalCentres.unitSpin_coe _ _
    rw [he]; exact hr
  have hopenU := CompactLocalCentres.isOpen_ambientChart (n := n) _
    (CompactLocalCentres.isOpen_chart (n := n) (R := g.fine) t.τ)
  have hA : ContDiffAt ℝ m (normalizedExtension U ∘ P) (coords r) :=
    ((hU.contDiffAt (hopenU.mem_nhds hfine)).comp (coords r) P.contDiff.contDiffAt).of_le hm
  have hB (e : Bond g.fine) : ContDiffAt ℝ m (bondTerm (n := n) t e) (coords r) :=
    (bondTerm_contDiffAt t e (coords_ne r)).of_le hm
  have hC (Y : g.Y) : ContDiffAt ℝ m (blockTerm (n := n) φ t Y) (coords r) :=
    (blockTerm_contDiffAt φ t Y r (hmean _ hr Y)).of_le hm
  have hBs : ContDiffAt ℝ m (∑ e : Bond g.fine, bondTerm (n := n) t e) (coords r) := by
    rw [Finset.sum_fn]; exact ContDiffAt.sum fun e _ => hB e
  have hCs : ContDiffAt ℝ m (∑ Y : g.Y, blockTerm (n := n) φ t Y) (coords r) := by
    rw [Finset.sum_fn]; exact ContDiffAt.sum fun Y _ => hC Y
  have he : normalizedExtension (E ∘ splitState) =ᶠ[nhds (coords r)]
      normalizedExtension U ∘ P + ∑ e : Bond g.fine, bondTerm t e +
        ∑ Y : g.Y, blockTerm φ t Y := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    simp only [Pi.add_apply, Finset.sum_apply]
    exact energy_split φ t U E hE hmean w hw
  have hjet : jointJet E r I v =
      iteratedFDeriv ℝ m (normalizedExtension (E ∘ splitState)) (coords r) (dirs I v) := rfl
  have href : iteratedFDeriv ℝ m (normalizedExtension U ∘ P) (coords r) (dirs I v) =
      refPart U r I v :=
    iteratedFDeriv_comp_clm hopenU hU P hfine hm (dirs I v)
  have hAB : ContDiffAt ℝ m (normalizedExtension U ∘ P + ∑ e : Bond g.fine, bondTerm t e)
      (coords r) := hA.add hBs
  rw [hjet, (he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_add_apply hAB hCs,
    iteratedFDeriv_add_apply hA hBs,
    iteratedFDeriv_sum_apply (f := fun e => bondTerm t e) (u := Finset.univ) fun e _ => hB e,
    iteratedFDeriv_sum_apply (f := fun Y => blockTerm φ t Y) (u := Finset.univ) fun Y _ => hC Y]
  simp only [add_apply, sum_apply]
  rw [href]
  rfl

/-- The bond jets sit at the at most four bonds of one of the differentiated sites. -/
theorem bondSum_bound (hg : g.Legal) (t : Tests) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (g : Grid) (e : Bond g.fine) (r : State g.X g.Y n) (m : ℕ)
      (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n), m ≤ 9 → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m (bondTerm t e) (coords r) (dirs I v)| ≤ C)
    (r : State g.X g.Y n) {m : ℕ} (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) (h1 : 1 ≤ m)
    (h9 : m ≤ 9) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |bondSum t r I v| ≤
      4 * C * Real.exp 1 * Real.exp (-(diameter (Sum.elim g.index id ∘ I) : ℝ)) := by
  classical
  let E := Real.exp (-(diameter (Sum.elim g.index id ∘ I) : ℝ))
  let j₀ : Fin m := ⟨0, h1⟩
  have hterm (e : Bond g.fine) :
      |iteratedFDeriv ℝ m (bondTerm t e) (coords r) (dirs I v)| ≤
        if I j₀ = Sum.inl e.1 ∨ I j₀ = Sum.inl e.tip then C * Real.exp 1 * E else 0 := by
    have h0 : 0 ≤ C * Real.exp 1 * E := by positivity
    by_cases hall : ∀ j, I j = Sum.inl e.1 ∨ I j = Sum.inl e.tip
    · rw [ite_eq_left (hall j₀)]
      have hd : diameter (Sum.elim g.index id ∘ I) ≤ 1 := by
        have he := (CompactMinimumComparison.index_dist_le g hg e.1 e.tip).trans
          (siteDist_tip e)
        refine diameter_le_of fun i j => ?_
        simp only [Function.comp_apply]
        rcases hall i with h | h <;> rcases hall j with h' | h' <;>
          simp only [h, h', Sum.elim_inl]
        · simp [siteDist]
        · exact he
        · rw [siteDist_comm]; exact he
        · simp [siteDist]
      have h1E : 1 ≤ Real.exp 1 * E := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (diameter (Sum.elim g.index id ∘ I) : ℝ) ≤ 1 := by exact_mod_cast hd
        linarith
      refine (hb g e r m I v h9 hv).trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_right hC h1E
    · obtain ⟨j, hj⟩ := not_forall.mp hall
      rw [not_or] at hj
      rw [bond_zero t e r I v hj.1 hj.2, abs_zero]
      split_ifs <;> first | exact h0 | exact le_rfl
  have hcard : (Finset.univ.filter fun e : Bond g.fine =>
      I j₀ = Sum.inl e.1 ∨ I j₀ = Sum.inl e.tip).card ≤ 4 := by
    rcases h : I j₀ with x | y
    · simpa only [Sum.inl.injEq] using card_incident x
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hterm e).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans_eq ?_
  push_cast
  ring

/-- Only the block of the first differentiated place contributes. -/
theorem blockSum_bound (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ} (hφ : IsBump φ) (t : Tests)
    {C : ℝ}
    (hb : ∀ (g : Grid), g.Legal → 10 ≤ g.L → ∀ φ, IsBump φ →
      ∀ (Y : g.Y) (r : State g.X g.Y n), 1 / 2 < ‖g.mean φ r.1 Y‖ →
      ∀ (m : ℕ) (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n), m ≤ 9 → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m (blockTerm φ t Y) (coords r) (dirs I v)| ≤ C)
    (hC : 0 ≤ C) (r : State g.X g.Y n) (hmean : ∀ Y, 1 / 2 < ‖g.mean φ r.1 Y‖) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) (h1 : 1 ≤ m) (h9 : m ≤ 9)
    (hv : ∀ j, ‖v j‖ ≤ 1) :
    |blockSum φ t r I v| ≤
      C * Real.exp (-(diameter (Sum.elim g.index id ∘ I) : ℝ)) := by
  classical
  have hne (Y : g.Y) : g.mean φ r.1 Y ≠ 0 := by
    rw [← norm_pos_iff]; exact (by norm_num : (0 : ℝ) < 1 / 2).trans (hmean Y)
  let j₀ : Fin m := ⟨0, h1⟩
  let Y₀ : g.Y := Sum.elim g.index id (I j₀)
  have hsum : blockSum φ t r I v =
      iteratedFDeriv ℝ m (blockTerm φ t Y₀) (coords r) (dirs I v) :=
    Finset.sum_eq_single Y₀ (fun Y _ hY =>
      block_jet_zero φ t Y r (hne Y) I v (j := j₀) (Ne.symm hY))
      (fun h => absurd (Finset.mem_univ _) h)
  rw [hsum]
  by_cases hall : ∀ j, Sum.elim g.index id (I j) = Y₀
  · have hd : diameter (Sum.elim g.index id ∘ I) ≤ 0 := by
      refine diameter_le_of fun i j => ?_
      simp only [Function.comp_apply, hall]
      simp [siteDist]
    rw [Nat.le_zero.mp hd, Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
    exact hb g hg hL φ hφ Y₀ r (hmean Y₀) m I v h9 hv
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    rw [block_jet_zero φ t Y₀ r (hne Y₀) I v (j := j) hj, abs_zero]
    positivity

/-- The bond jets depend only on the spins next to the differentiated blocks. -/
theorem bondSum_congr (hg : g.Legal) (t : Tests) {r r' : State g.X g.Y n} {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) (i : Fin m) {l : ℕ} (hl : 1 ≤ l)
    (hag : ∀ z, Sum.elim g.index id z ∈ ball (Sum.elim g.index id (I i)) l →
      joinState r z = joinState r' z) :
    bondSum t r I v = bondSum t r' I v := by
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hall : ∀ j, I j = Sum.inl e.1 ∨ I j = Sum.inl e.tip
  · have he := (CompactMinimumComparison.index_dist_le g hg e.1 e.tip).trans (siteDist_tip e)
    have hnear (a b : g.X) (ha : a = e.1 ∨ a = e.tip) (hb : b = e.1 ∨ b = e.tip) :
        g.index b ∈ ball (g.index a) l := by
      refine mem_ball_of_siteDist (le_trans ?_ hl)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp [siteDist]
      · exact he
      · rw [siteDist_comm]; exact he
      · simp [siteDist]
    obtain ⟨a, ha, hIa⟩ : ∃ a, (a = e.1 ∨ a = e.tip) ∧ I i = Sum.inl a := by
      rcases hall i with h | h
      · exact ⟨e.1, .inl rfl, h⟩
      · exact ⟨e.tip, .inr rfl, h⟩
    have hread (b : g.X) (hb : b = e.1 ∨ b = e.tip) : r.1 b = r'.1 b :=
      hag (Sum.inl b) (by rw [hIa]; exact hnear a b ha hb)
    exact bond_congr t e (hread _ (.inl rfl)) (hread _ (.inr rfl)) m _
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    rw [not_or] at hj
    rw [bond_zero t e r I v hj.1 hj.2, bond_zero t e r' I v hj.1 hj.2]

/-- The block jets depend only on the spins of the differentiated blocks. -/
theorem blockSum_congr (φ : ℝ → ℝ) (t : Tests) {r r' : State g.X g.Y n}
    (hmean : ∀ Y, g.mean φ r.1 Y ≠ 0) (hmean' : ∀ Y, g.mean φ r'.1 Y ≠ 0) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) (i : Fin m)
    (hag : ∀ z, (∃ j, Sum.elim g.index id (I j) = Sum.elim g.index id z) →
      joinState r z = joinState r' z) :
    blockSum φ t r I v = blockSum φ t r' I v := by
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hY : ∃ j, Sum.elim g.index id (I j) = Y
  · obtain ⟨j, hj⟩ := hY
    exact block_jet_congr φ t Y (hmean Y) (hmean' Y)
      (fun z hz => hag z ⟨j, hj.trans hz.symm⟩) m _
  · have h : Sum.elim g.index id (I i) ≠ Y := fun h => hY ⟨i, h⟩
    rw [block_jet_zero φ t Y r (hmean Y) I v h, block_jet_zero φ t Y r' (hmean' Y) I v h]

/-- The reference jet: size and dependence on far spins, at rate one in blocks. -/
theorem refPart_bounds (hg : g.Legal) {csp : ℝ} (h8 : 8 ≤ g.L * csp)
    {τ C b : ℝ} {P : ℕ} (hC : 0 ≤ C) (hb : 0 ≤ b) (U : Config g.X n → ℝ)
    (hjets : ∀ q ∈ chart τ, ∀ (m : ℕ) (I : Fin m → g.X) (v : Fin m → Amb n),
      1 ≤ m → m ≤ 8 → (∀ j, ‖v j‖ ≤ 1) →
      |jet U q I v| ≤ C * Real.exp (-csp * diameter I) ∧
      ∀ q' ∈ chart τ, ∀ (j : Fin m) (l : ℕ), (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
        |jet U q I v - jet U q' I v| ≤ C * b ^ P * Real.exp (-csp * l))
    (r : State g.X g.Y n) (hr : r.1 ∈ chart τ) {m : ℕ} (I : Fin m → g.X ⊕ g.Y)
    (v : Fin m → Amb n) (hI : admissibleJet I) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |refPart U r I v| ≤
        C * Real.exp 2 * Real.exp (-(diameter (Sum.elim g.index id ∘ I) : ℝ)) ∧
      ∀ r' : State g.X g.Y n, r'.1 ∈ chart τ → ∀ (i : Fin m) (l : ℕ), 3 ≤ l →
        (∀ z, Sum.elim g.index id z ∈ ball (Sum.elim g.index id (I i)) l →
          joinState r z = joinState r' z) →
        |refPart U r I v - refPart U r' I v| ≤ C * b ^ P * Real.exp (-(l : ℝ)) := by
  by_cases hfine : ∀ j, ∃ x, I j = Sum.inl x
  swap
  · obtain ⟨j, hj⟩ := not_forall.mp hfine
    have h0 (s : State g.X g.Y n) : refPart U s I v = 0 := by
      refine (iteratedFDeriv ℝ m _ _).map_coord_zero j (funext fun x => ?_)
      exact Pi.single_eq_of_ne (fun h => hj ⟨x, h.symm⟩) _
    refine ⟨?_, fun r' _ i l _ _ => ?_⟩
    · rw [h0, abs_zero]; positivity
    · rw [h0, h0, sub_self, abs_zero]; positivity
  choose x hx using hfine
  have hm8 : m ≤ 8 := by
    rcases hI.2 with h | ⟨h9, hright⟩
    · exact h
    · have := hright ⟨0, hI.1⟩
      rw [hx] at this
      exact absurd this (by simp)
  have he : Sum.elim g.index id ∘ I = g.index ∘ x :=
    funext fun j => by simp only [Function.comp_apply, hx j, Sum.elim_inl]
  have href (s : State g.X g.Y n) : refPart U s I v = jet U s.1 x v := by
    refine congrArg _ (funext fun j => funext fun y => ?_)
    classical
    simp only [dirs, hx j, Pi.single_apply, Sum.inl.injEq]
  have h := hjets r.1 hr m x v hI.1 hm8 hv
  refine ⟨?_, fun r' hr' i l hl hag => ?_⟩
  · rw [href, he]
    refine h.1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_diameter_le hg h8 x) hC
  · rw [href, href]
    have hagree (y : g.X) (hy : siteDist y (x i) ≤ g.L * (l - 2)) : r.1 y = r'.1 y := by
      refine hag (Sum.inl y) (mem_ball_of_siteDist ?_)
      have hd := index_dist_of_fine hg hy
      rw [hx i, Sum.elim_inl, Sum.elim_inl, siteDist_comm]
      omega
    refine (h.2 r'.1 hr' i _ hagree).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC (pow_nonneg hb P))
    have h3 : (3 : ℝ) ≤ l := by exact_mod_cast hl
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ l), Nat.cast_ofNat]
    have h9 := mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ l - 2 by linarith)
    nlinarith

end SigmaModel.CompactHistoryInput
