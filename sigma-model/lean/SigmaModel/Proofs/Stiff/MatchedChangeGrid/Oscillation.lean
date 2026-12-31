module

public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.Patch
public import SigmaModel.Proofs.Stiff.DiskExtension.Majorant
public import SigmaModel.Proofs.Moves.NoiseCandidate.Transport
public import SigmaModel.Proofs.Compact.MinimumMatch.NoiseIncrement
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# Single-site oscillation of the grid difference (P2:L2845–2849)
The incoming energy uses the fine match, the history uses the restricted block
match, and the noise, area and added-site increments cancel exactly.
-/

public section

namespace SigmaModel.MatchedChangeGrid

open Compact Stiff Finset
open CompactMinimumComparison

variable {g g' : Grid} {d : ℕ} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
variable {m : Match A A' s} {P : RulePatchMap g.index id g'.index id m}

private theorem target_singleton {R R' : ℕ} [NeZero R] [NeZero R']
    {x : Site R R} {F' : Finset (Site R' R')} {k : ℕ}
    (m₁ : Match {x} F' k) (hx : x ∈ neighbourhood {x} k) :
    F' = {(m₁.equiv ⟨x, hx⟩).val} := by
  classical
  ext a
  constructor
  · intro ha
    let a' : neighbourhood F' k :=
      ⟨a, Finset.mem_filter.mpr ⟨mem_univ _, a, ha, by simp [siteDist]⟩⟩
    let v := m₁.equiv.symm a'
    have hv : v.val ∈ ({x} : Finset (Site R R)) := (m₁.changed v).mpr (by simpa [v, a'])
    have hvx : v = ⟨x, hx⟩ := Subtype.ext (mem_singleton.mp hv)
    rw [mem_singleton, ← hvx]
    simp [v, a']
  · intro ha
    rw [mem_singleton] at ha
    rw [ha]
    exact (m₁.changed ⟨x, hx⟩).mp (mem_singleton_self _)

private theorem field_eq_off {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {fr : Amb (d+1) → Amb d → Amb (d+1)} {i : g.X ↪ ι} {z₀ z₁ : EuclidCoords ι d}
    {q₀ q₁ : Config g.X (d+1)} (h₀ : IsDiskField D V fr i z₀ q₀)
    (h₁ : IsDiskField D V fr i z₁ q₁) {u : g.X}
    (hoff : ∀ y ≠ i u, euclidSite z₀ y = euclidSite z₁ y) :
    ∀ x ≠ u, q₀ x = q₁ x := by
  intro x hx
  exact Subtype.ext (by rw [h₀ x, h₁ x, hoff (i x) (fun h => hx (i.injective h))])

private theorem diskBase_eq_energy {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {fr : Amb (d+1) → Amb d → Amb (d+1)} {i : g.X ↪ ι} {z : EuclidCoords ι d}
    {q : Config g.X (d+1)} (hq : IsDiskField D V fr i z q) :
    diskBase D V (fun x => fr (D.centres V x)) i z =
      D.incoming.U q + g.Wzero D.φ q V - Real.log (D.Z (q,V)) / D.b +
      (∑ x, Real.log (1-‖euclidSite z (i x)‖^2))/(2*D.b) +
      (∑ x : ι, if x ∈ Set.range i then 0 else ‖euclidSite z x‖^2/2) := by
  classical
  unfold diskBase
  rw [← show (fun x => (q x : Amb (d+1))) = fun x =>
    spinAt (D.centres V x : Amb (d+1)) (fr (D.centres V x)) (euclidSite z (i x)) from funext hq]
  dsimp only
  rw [normalizedExtension_coe]

private theorem diskBase_increment {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {fr : Amb (d+1) → Amb d → Amb (d+1)} {i : g.X ↪ ι} {z₀ z₁ : EuclidCoords ι d}
    {q₀ q₁ : Config g.X (d+1)} (h₀ : IsDiskField D V fr i z₀ q₀)
    (h₁ : IsDiskField D V fr i z₁ q₁) (u : g.X)
    (hoff : ∀ y ≠ i u, euclidSite z₀ y = euclidSite z₁ y) :
    diskBase D V (fun x => fr (D.centres V x)) i z₁ -
      diskBase D V (fun x => fr (D.centres V x)) i z₀ =
      (D.incoming.U q₁ - D.incoming.U q₀) +
      (g.Wzero D.φ q₁ V - g.Wzero D.φ q₀ V) -
      (Real.log (D.Z (q₁,V)) - Real.log (D.Z (q₀,V))) / D.b +
      (Real.log (1-‖euclidSite z₁ (i u)‖^2) - Real.log (1-‖euclidSite z₀ (i u)‖^2))/(2*D.b) := by
  rw [diskBase_eq_energy h₀, diskBase_eq_energy h₁]
  have harea : (∑ x, Real.log (1-‖euclidSite z₁ (i x)‖^2)) -
      (∑ x, Real.log (1-‖euclidSite z₀ (i x)‖^2)) =
      Real.log (1-‖euclidSite z₁ (i u)‖^2) - Real.log (1-‖euclidSite z₀ (i u)‖^2) := by
    rw [← sum_sub_distrib]
    refine sum_eq_single u (fun x _ hx => ?_) (by simp)
    rw [hoff _ (fun he => hx (i.injective he)), sub_self]
  have hpad : (∑ x : ι, if x ∈ Set.range i then 0 else ‖euclidSite z₁ x‖^2/2) =
      (∑ x : ι, if x ∈ Set.range i then 0 else ‖euclidSite z₀ x‖^2/2) := by
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [hoff _ (fun h => hx ⟨u, h.symm⟩)]
  rw [hpad]
  linear_combination harea / (2 * D.b)

private theorem incoming_increment (hf : GluedFineMatch.Stmt) (hg : g.Legal) (hg' : g'.Legal)
    (hL : g.L = g'.L) (hP : P.GridOffsets) (hs : 16 ≤ s)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse)
    (hcross : m.sameGrid = false → g.fine ≤ g'.fine ∧ g.coarse ≤ g'.coarse ∧ g'.remainder = 0)
    {D : ConditionalData g d} {D' : ConditionalData g' d} {τ η : ℝ} {s₀ : ℕ}
    (hm : IncrementMatch m.sameGrid τ 1 η s₀ D.incoming.U D'.incoming.U)
    (hmargin : s₀ ≤ g.L*s/4) (u : g.X) (hu : g.index u ∈ neighbourhood A (s/4))
    {u' : g'.X} (hu' : ∀ hx : g.index u ∈ neighbourhood A s, u' = (P.fine ⟨u, hx⟩).val)
    (q : Bool → Config g.X (d+1)) (q' : Bool → Config g'.X (d+1))
    (hchart : ∀ t, q t ∈ chart τ ∧ q' t ∈ chart τ)
    (hoff : ∀ x ≠ u, q false x = q true x) (hoff' : ∀ x ≠ u', q' false x = q' true x)
    (ha : ∀ t (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A (3*s/4) → q t x.val = q' t (P.fine x).val) :
    |(D.incoming.U (q true) - D.incoming.U (q false)) -
      (D'.incoming.U (q' true) - D'.incoming.U (q' false))| ≤
      Real.exp (-η * ((g.L*s/4 : ℕ) : ℝ)) := by
  classical
  obtain ⟨F', m₁, hs₁, he⟩ := hf g g' hg hg' hL A A' s m hs hsame hcross P hP
    {g.index u} (fun x hx => by rwa [mem_singleton.mp hx]) (by
      intro x hx y hy
      rw [mem_singleton.mp hy, mem_singleton.mp hx]) {u} (singleton_nonempty _) (by
      intro x hx
      rw [mem_singleton.mp hx]
      exact mem_singleton_self _)
  have hu₀ : u ∈ neighbourhood ({u} : Finset g.X) (g.L*s/4) := by
    exact mem_filter.mpr ⟨mem_univ _, u, mem_singleton_self _, by simp [siteDist]⟩
  have hF' : F' = {u'} := by
    rw [target_singleton m₁ hu₀]
    obtain ⟨_, hx, hh⟩ := he ⟨u, hu₀⟩
    rw [hh, hu' hx]
  have hag (t : Bool) : m₁.agree (q t) (q' t) := by
    intro x
    obtain ⟨hx, hx', hfx⟩ := he x
    rw [hfx]
    exact ha t ⟨x.val, hx'⟩ hx
  have h := hm {u} F' _ hmargin m₁ hs₁ _ _ _ _
    (hchart false).1 (hchart true).1 (hchart false).2 (hchart true).2
    (fun x hx => hoff x (by simpa using hx))
    (fun x hx => hoff' x (by simpa [hF'] using hx)) (hag false) (hag true)
  simpa using h

private theorem noise_history_increment (hg : g.Legal) (hg' : g'.Legal)
    {D : ConditionalData g d} {D' : ConditionalData g' d} (hφ : IsBump D.φ) (hφ' : D'.φ = D.φ)
    {Ch ch vh : ℝ} (hHist : HistoryIncrement D D' m.sameGrid Ch ch vh)
    (hP : P.GridOffsets) {V : Config g.Y (d+1)} {V' : Config g'.Y (d+1)} (hV : m.agree V V')
    {u : g.X} (hu : g.index u ∈ neighbourhood A (s/4)) {u' : g'.X}
    (hu' : ∀ hx : g.index u ∈ neighbourhood A s, u' = (P.fine ⟨u, hx⟩).val)
    (q : Bool → Config g.X (d+1)) (q' : Bool → Config g'.X (d+1))
    (hchart : ∀ t, (q t,V) ∈ D.HistoryDomain ∧ (q' t,V') ∈ D'.HistoryDomain)
    (hoff : ∀ x ≠ u, q false x = q true x) (hoff' : ∀ x ≠ u', q' false x = q' true x)
    (ha : ∀ t (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A (3*s/4) → q t x.val = q' t (P.fine x).val) :
    g.Wzero D.φ (q true) V - g.Wzero D.φ (q false) V =
      g'.Wzero D'.φ (q' true) V' - g'.Wzero D'.φ (q' false) V' ∧
    |(Real.log (D.Z (q true,V)) - Real.log (D.Z (q false,V))) -
      (Real.log (D'.Z (q' true,V')) - Real.log (D'.Z (q' false,V')))| ≤
      Ch * Real.exp (-ch * D.b - vh * ((s/2 : ℕ) : ℝ)) := by
  classical
  let Y : neighbourhood A (s/4) := ⟨g.index u, hu⟩
  let Y' := (m.equiv ⟨Y.val, neighbourhood_mono (show s/4 ≤ s by omega) hu⟩).val
  have hY' : g'.index u' = Y' := by
    rw [hu' (neighbourhood_mono (show s/4 ≤ s by omega) hu), P.fine_block]
  obtain ⟨m₁, P₁, hs₁, hP₁, hsub, hfine, hobs⟩ := singletonPatch P hP Y
  have hq (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood {Y.val} (s/2)}) :
      q t x.val = q' t (P₁.fine x).val := by
    rw [hfine x]
    exact ha t ⟨x.val, neighbourhood_mono (show 3*s/4 ≤ s by omega) (hsub x.property)⟩
      (hsub x.property)
  have hag (t : Bool) : P₁.agree (q t,V) (q' t,V') := by
    refine ⟨hq t, fun y => ?_⟩
    change V y.val = V' (P₁.observation y).val
    rw [hobs y]
    exact hV ⟨y.val, neighbourhood_mono (show 3*s/4 ≤ s by omega) (hsub y.property)⟩
  refine ⟨?_, ?_⟩
  · let y : neighbourhood ({Y.val} : Finset g.Y) (s/2) :=
      ⟨Y.val, mem_filter.mpr ⟨mem_univ _, _, mem_singleton_self _, by simp [siteDist]⟩⟩
    have hym : (m₁.equiv y).val = Y' := by
      have he := P₁.obs_block y
      change (P₁.observation y).val = (m₁.equiv y).val at he
      rw [← he, hobs y]
    have hmean (t : Bool) : g.mean D.φ (q t) (g.index u) =
        g'.mean D.φ (q' t) (g'.index u') := by
      rw [hY', ← hym]
      exact CompactNoiseCandidate.mean_match hφ hg hg' P₁ hP₁ y (hq t)
    have hVeq : V (g.index u) = V' (g'.index u') := by
      rw [hY']
      exact hV ⟨Y.val, neighbourhood_mono (show s/4 ≤ s by omega) hu⟩
    rw [hφ', Wzero_single D.φ V _ _ u hoff, Wzero_single D.φ V' _ _ u' hoff']
    simp only [Grid.noiseChord, hVeq, hmean]
  · have h := hHist {Y.val} {Y'} _ m₁ hs₁ P₁ hP₁
      _ (hchart false).1 _ (hchart true).1 _ (hchart false).2 _ (hchart true).2
      (fun x hx => hoff x (fun he => hx (by simp [he, Y]))) (fun _ _ => rfl)
      (fun x hx => hoff' x (fun he => hx (by simp [he, hY']))) (fun _ _ => rfl)
      (hag false) (hag true)
    simpa using h

/-- Oscillation when only the common coordinate of one inner-patch site is varied. -/
theorem fiber_oscillation (hf : GluedFineMatch.Stmt)
    {D : ConditionalData g d} {D' : ConditionalData g' d} {tests : Tests} {φ : ℝ → ℝ}
    {trunc : PassProfile (1/32) (1/16)} {L j s₀ : ℕ}
    {c B a csp M M' p Cc ac Ch ch vh η rate : ℝ} {Ader : ℕ → ℝ} {same : Bool}
    (hpair : ConditionalPair φ tests trunc L c B a csp M' p Cc ac Ch ch vh η (fun _ => M)
      Ader j s₀ same D D')
    (hP : P.GridOffsets) (hsame : m.sameGrid = same)
    (hτ : 0 < tests.τ) (hη : 0 < η) (hvh : 0 < vh)
    (hr₁ : rate ≤ 1 / 16) (hr₂ : rate ≤ vh / 16)
    (hLη : 8 ≤ (L : ℝ)*η) (hL : 1000000 < L) (hs : 16 ≤ s) (hs₀ : s₀ ≤ 2*s+1)
    (hb : max 1 (Real.log Ch / ch) ≤ D.b) (hCh : 0 < Ch) (hch : 0 < ch)
    {i : g.X ↪ Glued P} {i' : g'.X ↪ Glued P}
    {fr : Amb (d+1) → Amb d → Amb (d+1)}
    {V : Config g.Y (d+1)} {V' : Config g'.Y (d+1)}
    (hV : V ∈ chart tests.τ ∧ V' ∈ chart tests.τ ∧ m.agree V V')
    (u : g.X) (hu : g.index u ∈ neighbourhood A (s/4))
    {u' : g'.X} (hu' : ∀ hx : g.index u ∈ neighbourhood A s, u' = (P.fine ⟨u, hx⟩).val)
    (hi : i u = i' u') (z : Bool → EuclidCoords (Glued P) d)
    (hoff : ∀ x ≠ i u, euclidSite (z false) x = euclidSite (z true) x)
    (q : Bool → Config g.X (d+1)) (q' : Bool → Config g'.X (d+1))
    (hq : ∀ t, IsDiskField D V fr i (z t) (q t) ∧ q t ∈ chart (tests.τ/2) ∧
      IsDiskField D' V' fr i' (z t) (q' t) ∧ q' t ∈ chart (tests.τ/2))
    (ha : ∀ t (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A (3*s/4) → q t x.val = q' t (P.fine x).val) :
    let F := fun w => diskBase D' V' (fun x => fr (D'.centres V' x)) i' w -
      diskBase D V (fun x => fr (D.centres V x)) i w
    |F (z true) - F (z false)| ≤ 2 * Real.exp (-4*rate*s) := by
  obtain ⟨hgL, hg'L, _, hφ, hφ', ht, ht', _, _, hb', hin, hin', hsame', hcross, hinc, _, hhist⟩ :=
    hpair
  have b1 : 1 ≤ D.b := (le_max_left _ _).trans hb
  have bpos : 0 < D.b := zero_lt_one.trans_le b1
  have hLmul : 8 ≤ g.L*s := by rw [hgL]; nlinarith
  have hfloor : g.L*s ≤ 8*(g.L*s/4) := by omega
  have hmargin : s₀ ≤ g.L*s/4 := by
    have hbig : 4 * (2*s+1) ≤ L*s := by nlinarith
    rw [hgL]
    omega
  have hchart (t : Bool) : q t ∈ chart tests.τ ∧ q' t ∈ chart tests.τ :=
    ⟨fun e => ((hq t).2.1 e).trans_le (by linarith),
      fun e => ((hq t).2.2.2 e).trans_le (by linarith)⟩
  have hdom (t : Bool) : (q t,V) ∈ D.HistoryDomain ∧ (q' t,V') ∈ D'.HistoryDomain := by
    unfold ConditionalData.HistoryDomain
    rw [ht, ht']
    exact ⟨⟨(hchart t).1, fun e => (hV.1 e).trans_le (by linarith)⟩,
      ⟨(hchart t).2, fun e => (hV.2.1 e).trans_le (by linarith)⟩⟩
  have hOff := field_eq_off (hq false).1 (hq true).1 hoff
  have hoff₂ : ∀ x ≠ i' u', euclidSite (z false) x = euclidSite (z true) x := hi ▸ hoff
  have hOff' := field_eq_off (hq false).2.2.1 (hq true).2.2.1 hoff₂
  rw [← hsame] at hinc hhist
  have hU := incoming_increment hf hin.1 hin'.1 (hgL.trans hg'L.symm) hP hs
    (fun h => hsame' (hsame ▸ h))
    (fun h => by
      obtain ⟨h₁, h₂, h₃⟩ := hcross (hsame ▸ h)
      exact ⟨by omega, by omega, h₃⟩)
    hinc hmargin u hu hu' q q' hchart hOff hOff' ha
  have ⟨hW, hZ⟩ := noise_history_increment hin.1 hin'.1 hin.2.1 (hφ'.trans hφ.symm)
    hhist hP hV.2.2 hu hu' q q' hdom hOff hOff' ha
  have hU' : Real.exp (-η * ((g.L*s/4 : ℕ) : ℝ)) ≤ Real.exp (-4*rate*s) := by
    have h₁ : (L : ℝ) * (s : ℝ) ≤ 8 * ((g.L*s/4 : ℕ) : ℝ) := by
      rw [← hgL]
      exact_mod_cast hfloor
    have h₂ := mul_le_mul_of_nonneg_right hLη (Nat.cast_nonneg (α := ℝ) s)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hη.le
    have h₄ := mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg (α := ℝ) s)
    exact Real.exp_le_exp.mpr (by nlinarith only [h₂, h₃, h₄, Nat.cast_nonneg (α := ℝ) s])
  have hZ' : Ch * Real.exp (-ch * D.b - vh * ((s/2 : ℕ) : ℝ)) ≤
      Real.exp (-4*rate*s) := by
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (CentreDiskExtension.history_small hCh hch hb)
      (Real.exp_nonneg _)).trans ?_
    rw [one_mul]
    have h₁ : (s : ℝ) ≤ 4 * ((s/2 : ℕ) : ℝ) := by
      exact_mod_cast (show s ≤ 4*(s/2) by omega)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hvh.le
    have h₃ := mul_le_mul_of_nonneg_right hr₂ (Nat.cast_nonneg (α := ℝ) s)
    exact Real.exp_le_exp.mpr (by nlinarith only [h₂, h₃])
  have hUeq := diskBase_increment (hq false).1 (hq true).1 u hoff
  have hUeq' := diskBase_increment (hq false).2.2.1 (hq true).2.2.1 u' hoff₂
  rw [← hb', ← hi] at hUeq'
  let X := (D.incoming.U (q true) - D.incoming.U (q false)) -
    (D'.incoming.U (q' true) - D'.incoming.U (q' false))
  let Y := (Real.log (D.Z (q true,V)) - Real.log (D.Z (q false,V))) -
    (Real.log (D'.Z (q' true,V')) - Real.log (D'.Z (q' false,V')))
  have he : (diskBase D' V' (fun x => fr (D'.centres V' x)) i' (z true) -
      diskBase D V (fun x => fr (D.centres V x)) i (z true)) -
      (diskBase D' V' (fun x => fr (D'.centres V' x)) i' (z false) -
      diskBase D V (fun x => fr (D.centres V x)) i (z false)) = Y / D.b - X := by
    dsimp [X,Y]
    linear_combination hUeq' - hUeq - hW
  change |_ - _| ≤ _
  rw [he]
  have hy : |Y / D.b| ≤ Real.exp (-4*rate*s) := by
    rw [abs_div, abs_of_pos bpos]
    exact (div_le_self (abs_nonneg _) b1).trans (hZ.trans hZ')
  exact (abs_sub _ _).trans ((add_le_add hy (hU.trans hU')).trans_eq (by ring))

end SigmaModel.MatchedChangeGrid
