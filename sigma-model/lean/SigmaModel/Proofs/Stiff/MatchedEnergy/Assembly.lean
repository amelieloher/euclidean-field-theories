module

public import SigmaModel.Statements.Stiff.MatchedEnergyParts
public import SigmaModel.Statements.Stiff.MatchedEnergy
public import SigmaModel.Proofs.Stiff.MatchedEnergy.BondIncrement
import SigmaModel.Proofs.Moves.FineMatch.Means
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# The matched energies from their parts, P2:L1976–1980, L2452–2463

The penalty and the noise terms change by equal amounts between matched changes. The incoming
energy is compared by `BlockIncrement` on the fine torus and by the match itself at the last stage.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

namespace MatchedEnergyParts

variable {n : ℕ}

private theorem mem_self {R : ℕ} [NeZero R] {D : Finset (Site R R)} {l : ℕ} {x : Site R R}
    (h : x ∈ D) : x ∈ Compact.neighbourhood D l := by
  simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, h, by simp [siteDist]⟩

/-- With the penalty the increments match as before, from margin one on. -/
theorem spinEnergy_match {R R' : ℕ} [NeZero R] [NeZero R'] (hR : 3 ≤ R) (hR' : 3 ≤ R') {same : Bool}
    {τ C η : ℝ} {s₀ : ℕ} {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
    (t : Tests) (h : IncrementMatch same τ C η s₀ U U') :
    IncrementMatch same τ C η (max 1 s₀) (spinEnergy t U) (spinEnergy t U') := by
  intro A A' s hs m hm q₀ q₁ v₀ v₁ h1 h2 h3 h4 h5 h6 h7 h8
  have e := BondIncrement.proof n R R' hR hR' A A' s m ((le_max_left _ _).trans hs)
    (t.B t.δ) q₀ q₁ v₀ v₁ h5 h6 h7 h8
  have e' : (spinEnergy t U q₁ - spinEnergy t U q₀) - (spinEnergy t U' v₁ - spinEnergy t U' v₀) =
      (U q₁ - U q₀) - (U' v₁ - U' v₀) := by
    simp only [spinEnergy, Tests.V]
    linear_combination t.ζ * e
  rw [e']
  exact h A A' s ((le_max_right _ _).trans hs) m hm q₀ q₁ v₀ v₁ h1 h2 h3 h4 h5 h6 h7 h8

/-- The restriction of a patch map to a smaller changed set. -/
theorem exists_restriction (hM : MatchRestriction.Stmt) {X Y X' Y' : Type} {R R' : ℕ} [NeZero R]
    [NeZero R'] {block : X → Site R R} {obs : Y → Site R R} {block' : X' → Site R' R'}
    {obs' : Y' → Site R' R'} {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
    {m : Match A A' l} (P : RulePatchMap block obs block' obs' m) {B : Finset (Site R R)}
    {B' : Finset (Site R' R')} {s : ℕ}
    (h1 : Compact.neighbourhood B s ⊆ Compact.neighbourhood A l)
    (h2 : Compact.neighbourhood B' s ⊆ Compact.neighbourhood A' l)
    (h3 : ∀ x : Compact.neighbourhood A l, x.val ∈ B ↔ (m.equiv x).val ∈ B') :
    ∃ (m' : Match B B' s) (P' : RulePatchMap block obs block' obs' m'),
      m'.sameGrid = m.sameGrid ∧ m'.sign = m.sign ∧
      (∀ x h, (P'.fine x).val = (P.fine ⟨x.val, h⟩).val) ∧
      (∀ y h, (P'.observation y).val = (P.observation ⟨y.val, h⟩).val) ∧
      ∀ (x : Compact.neighbourhood B s) h, (m'.equiv x).val = (m.equiv ⟨x.val, h⟩).val := by
  obtain ⟨m', e1, e2, -, e4⟩ := hM R R' A A' l m B B' s h1 h2 h3
  have key : ∀ x : Compact.neighbourhood A l, x.val ∈ Compact.neighbourhood B s ↔
      (m.equiv x).val ∈ Compact.neighbourhood B' s := by
    intro x
    constructor
    · intro hx
      rw [← e4 ⟨x.val, hx⟩ x.2]
      exact (m'.equiv _).2
    · intro hx
      let y := m'.equiv.symm ⟨_, hx⟩
      have hy : (m'.equiv y).val = (m.equiv x).val := by simp [y]
      rw [e4 y (h1 y.2)] at hy
      have := congrArg Subtype.val (m.equiv.injective (Subtype.ext hy))
      rw [← this]
      exact y.2
  have lift : ∀ {Z Z' : Type} (f : Z → Site R R) (f' : Z' → Site R' R')
      (F : {x // f x ∈ Compact.neighbourhood A l} ≃ {x // f' x ∈ Compact.neighbourhood A' l}),
      (∀ x, f' (F x).val = (m.equiv ⟨f x.val, x.property⟩).val) →
      ∃ F' : {x // f x ∈ Compact.neighbourhood B s} ≃ {x // f' x ∈ Compact.neighbourhood B' s},
        ∀ x h, (F' x).val = (F ⟨x.val, h⟩).val := by
    intro Z Z' f f' F hF
    refine ⟨{ toFun := fun x => ⟨(F ⟨x.val, h1 x.2⟩).val, ?_⟩
              invFun := fun x => ⟨(F.symm ⟨x.val, h2 x.2⟩).val, ?_⟩
              left_inv := ?_
              right_inv := ?_ }, fun x h => rfl⟩
    · rw [hF]
      exact (key ⟨f x.val, h1 x.2⟩).1 x.2
    · have := hF (F.symm ⟨x.val, h2 x.2⟩)
      rw [Equiv.apply_symm_apply] at this
      refine (key ⟨_, (F.symm ⟨x.val, h2 x.2⟩).2⟩).2 ?_
      rw [← this]
      exact x.2
    · exact fun x => Subtype.ext (by simp)
    · exact fun x => Subtype.ext (by simp)
  obtain ⟨F, hF⟩ := lift block block' P.fine P.fine_block
  obtain ⟨G, hG⟩ := lift obs obs' P.observation P.obs_block
  refine ⟨m', ⟨F, G, fun x => ?_, fun y => ?_⟩, e1, e2, hF, hG, e4⟩
  · rw [hF x (h1 x.2), P.fine_block]
    exact (e4 ⟨block x.val, x.2⟩ (h1 x.2)).symm
  · rw [hG y (h1 y.2), P.obs_block]
    exact (e4 ⟨obs y.val, y.2⟩ (h1 y.2)).symm

/-- P2:L2459–2463, the last stage. -/
theorem terminalMatchedEnergy_of (hM : MatchRestriction.Stmt) : TerminalMatchedEnergy.Stmt := by
  classical
  intro n _ η _ s₀ t _ same R R' _ _ hR hR' U U' hU b _ rules rules' E E' budget cap budget' cap'
    A A' l m hm p B B' s hs h1 h2 h3 r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' ha ha' hp₀ hp₁
  obtain ⟨m', P', e1, -, e3, -, -⟩ := exists_restriction hM p h1 h2 h3
  have key := spinEnergy_match hR hR' t hU B B' s (by omega) m' (e1.trans hm) r₀.1 r₁.1 r₀'.1
    r₁'.1 hr₀ hr₁ hr₀' hr₁' (fun x hx => ha (.inl x) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩))
    (fun x hx => ha' (.inl x) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩)) ?_ ?_
  · change |((if r₁.1 ∈ chart t.τ then spinEnergy t U r₁.1 else 0) -
      (if r₀.1 ∈ chart t.τ then spinEnergy t U r₀.1 else 0)) -
      ((if r₁'.1 ∈ chart t.τ then spinEnergy t U' r₁'.1 else 0) -
      (if r₀'.1 ∈ chart t.τ then spinEnergy t U' r₀'.1 else 0))| ≤ 1 * b^0 * _ * _
    have c0 : r₀.1 ∈ chart t.τ := hr₀
    have c1 : r₁.1 ∈ chart t.τ := hr₁
    have c0' : r₀'.1 ∈ chart t.τ := hr₀'
    have c1' : r₁'.1 ∈ chart t.τ := hr₁'
    rw [ite_eq_left c0, ite_eq_left c1, ite_eq_left c0', ite_eq_left c1', pow_zero, mul_one]
    exact key
  all_goals
    intro x
    have hx : (P'.fine ⟨x.val, x.2⟩).val = (m'.equiv x).val := P'.fine_block ⟨x.val, x.2⟩
    have hy : (P'.fine ⟨x.val, x.2⟩).val = (p.fine ⟨x.val, h1 x.2⟩).val := e3 ⟨x.val, x.2⟩ (h1 x.2)
    rw [← hx, hy]
    first | exact hp₀.1 ⟨x.val, h1 x.2⟩ | exact hp₁.1 ⟨x.val, h1 x.2⟩

/-- A sum over the blocks of a function of the noise chords changes by the same amount. -/
theorem noise_match {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal) {φ : ℝ → ℝ} (hφ : IsBump φ)
    {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
    {P : RulePatchMap g.index id g'.index id m} (hP : P.GridOffsets) (f : ℝ → ℝ)
    {r₀ r₁ : State g.X g.Y n} {r₀' r₁' : State g'.X g'.Y n}
    (h1 : ∀ x, g.index x ∉ A → r₀.1 x = r₁.1 x) (h2 : ∀ Y ∉ A, r₀.2 Y = r₁.2 Y)
    (h3 : ∀ x, g'.index x ∉ A' → r₀'.1 x = r₁'.1 x) (h4 : ∀ Y ∉ A', r₀'.2 Y = r₁'.2 Y)
    (h5 : P.agree r₀ r₀') (h6 : P.agree r₁ r₁') :
    (∑ Y, f (g.noiseChord φ r₁.1 r₁.2 Y)) - ∑ Y, f (g.noiseChord φ r₀.1 r₀.2 Y) =
      (∑ Y, f (g'.noiseChord φ r₁'.1 r₁'.2 Y)) - ∑ Y, f (g'.noiseChord φ r₀'.1 r₀'.2 Y) := by
  classical
  have hz : ∀ {h : Grid} {D : Finset h.Y} {r r' : State h.X h.Y n},
      (∀ x, h.index x ∉ D → r.1 x = r'.1 x) → (∀ Y ∉ D, r.2 Y = r'.2 Y) → ∀ Y ∉ D,
      h.noiseChord φ r.1 r.2 Y = h.noiseChord φ r'.1 r'.2 Y := by
    intro h D r r' e1 e2 Y hY
    have hm : h.mean φ r.1 Y = h.mean φ r'.1 Y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : h.index x = Y
      · rw [e1 x (hx ▸ hY)]
      · have : h.Q φ Y x = 0 := by simp [Grid.Q, Grid.raw, hx]
        rw [this, zero_smul, zero_smul]
    unfold Grid.noiseChord
    rw [hm, e2 Y hY]
  have ho : ∀ Y : Compact.neighbourhood A s,
      (P.observation ⟨Y.val, Y.2⟩).val = (m.equiv Y).val := fun Y => P.obs_block ⟨Y.val, Y.2⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ A) fun Y _ hY => by rw [hz h1 h2 Y hY, sub_self],
    ← Finset.sum_subset (Finset.subset_univ A') fun Y _ hY => by rw [hz h3 h4 Y hY, sub_self]]
  refine Finset.sum_bij (fun Y hY => (m.equiv ⟨Y, mem_self hY⟩).val) ?_ ?_ ?_ ?_
  · exact fun Y hY => (m.changed ⟨Y, mem_self hY⟩).1 hY
  · intro Y hY Z hZ h
    exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))
  · intro Y hY
    refine ⟨(m.equiv.symm ⟨Y, mem_self hY⟩).val, ?_, by simp⟩
    rw [m.changed, Equiv.apply_symm_apply]
    exact hY
  · intro Y hY
    let Z : Compact.neighbourhood A s := ⟨Y, mem_self hY⟩
    have e1 := FineMatch.match_noiseChord hg hg' hP hφ Z r₁.1 r₁'.1 r₁.2 r₁'.2
      (fun x _ => h6.1 x) (by rw [← ho Z]; exact h6.2 ⟨Z.val, Z.2⟩)
    have e0 := FineMatch.match_noiseChord hg hg' hP hφ Z r₀.1 r₀'.1 r₀.2 r₀'.2
      (fun x _ => h5.1 x) (by rw [← ho Z]; exact h5.2 ⟨Z.val, Z.2⟩)
    exact congrArg₂ (fun a b => f a - f b) e1 e0

/-- P2:L1976–1980, L2452–2457, the observation stages. -/
theorem observationMatchedEnergy_of (hM : MatchRestriction.Stmt) (hB : BlockIncrement.Stmt) :
    ObservationMatchedEnergy.Stmt := by
  classical
  intro n _ φ hφ η hη L hL hLη t ht s₀ hs₀
  refine ⟨((L+1)^2 : ℕ) * Real.exp η, by positivity, ?_⟩
  intro a a' hg hg' haL haL' same hsame hcross hU cm b _ rules rules' E E' budget cap budget' cap'
    A A' l m hm p hp B B' s hs h1 h2 h3 r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' ha ha' hp₀ hp₁
  obtain ⟨m', P', e1, e2, e3, e4, e5⟩ := exists_restriction hM p h1 h2 h3
  have hR : ∀ g : Grid, g.Legal → 3 ≤ g.fine := fun g hg => by
    obtain ⟨q1, q2, q3, -⟩ := hg
    exact q1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans q3)
  have hP' : P'.GridOffsets := by
    intro x j
    have := hp ⟨x.val, h1 x.2⟩ j
    rw [← e3 x (h1 x.2)] at this
    rw [e2]
    exact this
  have c0 : r₀.1 ∈ chart t.τ := hr₀
  have c1 : r₁.1 ∈ chart t.τ := hr₁
  have c0' : r₀'.1 ∈ chart t.τ := hr₀'
  have c1' : r₁'.1 ∈ chart t.τ := hr₁'
  have f1 : ∀ x, a.g.index x ∉ B → r₀.1 x = r₁.1 x := fun x hx =>
    ha (.inl x) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩)
  have f2 : ∀ Y ∉ B, r₀.2 Y = r₁.2 Y := fun x hx =>
    ha (.inr x) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩)
  have f3 : ∀ x, a'.g.index x ∉ B' → r₀'.1 x = r₁'.1 x := fun x hx =>
    ha' (.inl x) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩)
  have f4 : ∀ Y ∉ B', r₀'.2 Y = r₁'.2 Y := fun x hx =>
    ha' (.inr x) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩)
  have a0 : P'.agree r₀ r₀' :=
    ⟨fun x => by rw [e3 x (h1 x.2)]; exact hp₀.1 ⟨x.val, h1 x.2⟩,
      fun y => by rw [e4 y (h1 y.2)]; exact hp₀.2 ⟨y.val, h1 y.2⟩⟩
  have a1 : P'.agree r₁ r₁' :=
    ⟨fun x => by rw [e3 x (h1 x.2)]; exact hp₁.1 ⟨x.val, h1 x.2⟩,
      fun y => by rw [e4 y (h1 y.2)]; exact hp₁.2 ⟨y.val, h1 y.2⟩⟩
  -- the margins
  have hs1 : s₀ ≤ L*((s₀+L-1)/L) := by
    have := Nat.lt_mul_div_succ (s₀+L-1) (show 0 < L by omega)
    rw [mul_add, mul_one] at this
    omega
  have hs2 : L*(2+2*((s₀+L-1)/L)) ≤ L*(s-2) := Nat.mul_le_mul_left _ (by omega)
  have hs3 : max 1 s₀ ≤ L*(s-2)/2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have h4 : L*(2+2*((s₀+L-1)/L)) = 2*L + 2*(L*((s₀+L-1)/L)) := by ring
    rw [h4] at hs2
    omega
  have key := hB n a.g a'.g hg hg' (haL.trans haL'.symm) t.τ 1 η (max 1 s₀) same
    (spinEnergy t a.I.U) (spinEnergy t a'.I.U) ht.2.2.2.2.1 zero_le_one hη
    (spinEnergy_match (hR _ hg) (hR _ hg') t hU) B B' s m' (e1.trans hm) (by omega)
    (by rw [haL]; exact hs3) hsame hcross P' hP' r₀.1 r₁.1 r₀'.1 r₁'.1 c0 c1 c0' c1' f1 f3
    (fun x => a0.1 x) (fun x => a1.1 x)
  have n1 := noise_match hg hg' hφ hP' (fun c => c^2/2) f1 f2 f3 f4 a0 a1
  have n2 := noise_match hg hg' hφ hP' (fun c => t.B (t.h*t.δ) c) f1 f2 f3 f4 a0 a1
  change |((if r₁.1 ∈ chart t.τ then a.g.Aincoming φ t a.I.U r₁ else 0) -
    (if r₀.1 ∈ chart t.τ then a.g.Aincoming φ t a.I.U r₀ else 0)) -
    ((if r₁'.1 ∈ chart t.τ then a'.g.Aincoming φ t a'.I.U r₁' else 0) -
    (if r₀'.1 ∈ chart t.τ then a'.g.Aincoming φ t a'.I.U r₀' else 0))| ≤ _ * b^0 * _ * _
  rw [ite_eq_left c0, ite_eq_left c1, ite_eq_left c0', ite_eq_left c1', pow_zero, mul_one]
  have hsplit : (a.g.Aincoming φ t a.I.U r₁ - a.g.Aincoming φ t a.I.U r₀) -
      (a'.g.Aincoming φ t a'.I.U r₁' - a'.g.Aincoming φ t a'.I.U r₀') =
      (spinEnergy t a.I.U r₁.1 - spinEnergy t a.I.U r₀.1) -
        (spinEnergy t a'.I.U r₁'.1 - spinEnergy t a'.I.U r₀'.1) := by
    simp only [Grid.Aincoming, Grid.Wzero, Grid.Nzero, spinEnergy]
    linear_combination n1 + t.ζ * n2
  rw [hsplit]
  rw [haL] at key
  refine key.trans ?_
  have hc : ((Finset.univ.filter fun x : a.g.X => a.g.index x ∈ B).card : ℝ) ≤
      ((L+1)^2 : ℕ) * B.card := by
    have := CompactHistoryInput.card_children hg B
    rw [haL] at this
    exact_mod_cast this
  have hexp : Real.exp (-η * ((L*(s-2)/2 : ℕ) : ℝ)) ≤ Real.exp η * Real.exp (-1*s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : L*(s-2) ≤ 2*(L*(s-2)/2) + 1 := by omega
    have h6 : ((L : ℝ)*(s-2)) ≤ 2*((L*(s-2)/2 : ℕ) : ℝ) + 1 := by
      have : ((s-2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [← this]
      exact_mod_cast h5
    have h7 : (4 : ℝ) ≤ s := by exact_mod_cast (by omega : 4 ≤ s)
    have h8 := mul_le_mul_of_nonneg_right hLη (by linarith : (0 : ℝ) ≤ (s : ℝ) - 2)
    have h9 := mul_le_mul_of_nonneg_left h6 hη.le
    nlinarith
  calc _ ≤ 1 * (((L+1)^2 : ℕ) * (B.card : ℝ)) * (Real.exp η * Real.exp (-1*s)) := by
        gcongr
    _ = _ := by ring

end MatchedEnergyParts
end SigmaModel
