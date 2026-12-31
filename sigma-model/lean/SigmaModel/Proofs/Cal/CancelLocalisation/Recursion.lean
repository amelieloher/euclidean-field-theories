module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Proofs.Cal.CancelLocalisation.Transport
import SigmaModel.Proofs.Cal.CancelLocalisation.Patch
import SigmaModel.Proofs.Cal.CancelLocalisation.Exterior
import SigmaModel.Proofs.Stiff.ChainConditional

/-!
# One step of the localised recursion, P2:L4908–4928 (for `CalCancelLocalisation`)

The test one level up differs from the true one by the error one level below, plus the errors
of the retraction, of the history undo, of the large residuals and, at the first step, of
pinning.
-/

public section

open MeasureTheory
open scoped ENNReal
open Classical

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal

/-- A site lies in every patch about it. -/
theorem mem_ball_self {R : ℕ} [NeZero R] (x : Site R R) (m : ℕ) : x ∈ Compact.ball x m := by
  refine (CompactPass.mem_ball_iff x x m).2 ?_
  simp [siteMaxDist]

/-- A site within lattice distance `m` lies in the patch of radius `m`. -/
theorem mem_ball_of_siteDist_le {R : ℕ} [NeZero R] {x z : Site R R} {m : ℕ}
    (h : siteDist z x ≤ m) : z ∈ Compact.ball x m := by
  refine (CompactPass.mem_ball_iff x z m).2 (le_trans ?_ h)
  rw [Bg.PathGeometry.dist_comm]
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- The data of a step which keeps the residual field concentrated at `V`. -/
@[expose] def Concentrated {s : Schedule} {hs : s.Valid} (D : Chain s hs) (r : Rules) (j : Fin s.J)
    (V : Level s true j.succ) (ε CT t : ℝ) : Prop :=
  ∃ T : s.LevelSite true j.castSucc → Amb s.n,
    (∀ e : Bond (s.sideAt true j.castSucc), ‖T e.tip - T e.1‖ ≤ ε/16) ∧
    ∀ x, Cal.residual D r j V {q | ε/16 + CT*ε^3 < ‖(q x : Amb s.n) - T x‖} ≤ ENNReal.ofReal t

/-- **Pinning the centres outside a patch**: the mean of a test of the patch changes by the
exterior influence. -/
theorem pinned_patch (r : Rules) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
      ∀ (j : Fin s.J) (V : Level s true j.succ), V ∈ levelSupport D r.t true j.succ →
      ∀ (Ce ce : ℝ), 0 ≤ Ce → 0 ≤ D.b j.val →
      (∀ (A B : Finset (s.grid hs true j).Y) (radius : ℕ), A.Nonempty →
        Compact.neighbourhood A radius ⊆ B →
        ∀ a a', pinnedAdmissible B r.t ((D.laws true).centres j) V a →
          pinnedAdmissible B r.t ((D.laws true).centres j) V a' →
          let read := fun (q : Level s true j.castSucc) (x : freeSites (s.grid hs true j) A) =>
            q x.val
          (Bg.tv ((pinned D r j B V a).map read) ((pinned D r j B V a').map read)).toReal ≤
            Ce*D.b j.val*A.card*Real.exp (-ce*radius)) →
      (s.grid hs true j).Legal → 10 ≤ (s.grid hs true j).L →
      ∀ (y : s.LevelSite true j.succ) (x : s.LevelSite true j.castSucc),
        (s.grid hs true j).index x = y → ∀ m : ℕ, 40 ≤ m →
      ∀ (l : ℕ) (G : Level s true j.castSucc → Tensor s.n l) (M : ℝ), Measurable G → 0 < M →
        (∀ q, ‖G q‖ ≤ M) → (∀ q q', Set.EqOn q q' (Compact.ball x m) → G q = G q') →
        let B := Compact.ball y (m/2)
        ‖(∫ q, G q ∂Cal.residual D r j V) -
          ∫ q, G q ∂pinned D r j B V (fun x => (D.laws true).centres j V x.val)‖ ≤
          2*M*(Ce*D.b j.val*(2*(m : ℝ)+1)^2*Real.exp (-ce*((m/5 : ℕ) : ℝ))) := by
  obtain ⟨H₀, hH₀, hpin⟩ := residual_pinned r hr
  refine ⟨H₀, hH₀, fun s hs D hH hD j V hV Ce ce hCe hb hext hg hL y x hx m hm => ?_⟩
  intro l G M hG hM hGb hloc Bs
  let _ := s.levelNeZero hs true j.castSucc
  let _ := s.levelNeZero hs true j.succ
  let _ : NeZero (s.grid hs true j).fine := s.levelNeZero hs true j.castSucc
  let _ : NeZero (s.grid hs true j).coarse := s.levelNeZero hs true j.succ
  let g := s.grid hs true j
  let P : Finset g.X := Compact.ball x m
  let A : Finset g.Y := P.image g.index
  have hA : A.Nonempty := ⟨g.index x, Finset.mem_image_of_mem _ (mem_ball_self x m)⟩
  have hcard : A.card ≤ (2*m+1)^2 := Finset.card_image_le.trans (card_patch_le x m)
  have hnear : Compact.neighbourhood A (m/5) ⊆ Bs := by
    intro w hw
    rw [Compact.neighbourhood, Finset.mem_filter] at hw
    obtain ⟨-, a, ha, haw⟩ := hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    refine mem_ball_of_siteDist_le ?_
    have h1 := GluedGeometry.mul_siteDist_index_le g hg x z
    have h2 : @siteDist g.fine g.fine x z ≤ 2*m :=
      ChainConditional.siteDist_le_of_mem_ball (x := x) hz
    have h3 : siteDist (g.index x) (g.index z) ≤ m/5 + 2 := by
      have hL' : 10 ≤ g.L := hL
      have h5 := Nat.mul_le_mul_right (siteDist (g.index x) (g.index z) - 2) hL'
      rw [Nat.mul_sub, Nat.mul_sub] at h5
      omega
    rw [hx] at h3
    have h6 := Bg.PathGeometry.dist_triangle w (g.index z) y
    rw [Bg.PathGeometry.dist_comm (g.index z) y] at h6
    exact h6.trans ((Nat.add_le_add haw h3).trans (by omega))
  set e := Ce*D.b j.val*(2*(m : ℝ)+1)^2*Real.exp (-ce*((m/5 : ℕ) : ℝ)) with he
  have he0 : 0 ≤ e := by positivity
  have htv := fun a a' ha ha' => (hext A Bs (m/5) hA hnear a a' ha ha').trans
    (show Ce*D.b j.val*A.card*Real.exp (-ce*((m/5 : ℕ) : ℝ)) ≤ e by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (Real.exp_nonneg _)
      exact_mod_cast hcard)
  obtain ⟨-, h⟩ := hpin s hs D hH hD j V hV A Bs e he0 htv
  refine h (Tensor s.n l) G M hG hM hGb fun q q' hq => hloc q q' fun z hz => ?_
  refine hq z ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩

section Child

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}
  {l : ℕ} {S : SmoothTests s l} {i₀ i₁ : Fin (s.J+1)} {m : ℕ} {ε B C c : ℝ} {P : ℕ}
  {F : TensorTests s l} {j : Fin s.J} {V : Level s true j.succ} {h t CT a : ℝ}

/-- The good set of a patch is measurable. -/
theorem measurableSet_cancelGood (hs : s.Valid) (i : Fin (s.J+1)) (x : s.LevelSite true i)
    (m : ℕ) (ε : ℝ) : MeasurableSet {q : Level s true i | cancelGood i x m ε q} := by
  let _ := s.levelNeZero hs true i
  have h : {q : Level s true i | cancelGood i x m ε q} =
      ⋂ e : Bond (s.sideAt true i), ⋂ (_ : e.1 ∈ Compact.ball x m),
        ⋂ (_ : e.tip ∈ Compact.ball x m), {q | chord q e ≤ 3*ε} := by
    ext q
    simp [cancelGood]
  rw [h]
  refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
  have h1 (z : s.LevelSite true i) : Measurable fun q : Level s true i => (q z : Amb s.n) :=
    measurable_subtype_coe.comp (measurable_pi_apply z)
  unfold chord
  exact ((h1 e.1).sub (h1 e.tip)).norm

/-- **A later step**: the cutoff of the previous test against the true one. -/
theorem later_child {χ : PassProfile 1 2} {mode : Option Bool}
    (hT : TestBounds D r l i₀ i₁ B C c P F) (hreg : S.Regular hs mode i₀ i₁ m ε B)
    (hj0 : i₀ < j.castSucc) (hj1 : j.castSucc ≤ i₁) (x : s.LevelSite true j.castSucc)
    (hcp : Coupled D r E j V h) (hcon : Concentrated D r j V ε CT t)
    (hε : 0 < ε) (hCT : CT*ε^2 ≤ 1/16) (hh : 0 ≤ h) (ht : 0 ≤ t) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hprev : ∀ u, u ∈ levelSupport D r.t true j.castSucc → cancelGood j.castSucc x m ε u →
      ‖S.f j.castSucc x u - F j.castSucc x u‖ ≤ a) :
    ‖(∫ q, S.cutoff hs χ j.castSucc x m ε q ∂Cal.residual D r j V) -
      ∫ q, F j.castSucc x q ∂E.reverse.steps j V‖ ≤ a + 2*B*((2*(m : ℝ)+1)^2 * (h+t)) := by
  let _ := s.levelNeZero hs true j.castSucc
  obtain ⟨T, hT1, htail⟩ := hcon
  obtain ⟨hm, hb, hloc, hconst, -⟩ := hreg j.castSucc hj0 hj1 x
  have hF := hT j.castSucc hj0.le hj1 x
  rw [norm_sub_rev]
  refine transport hcp hT1 htail hε.le hCT hh ht hB ha hF.1 (fun u hu => (hF.2.1 u hu).1)
    (measurable_cutoff S χ j.castSucc x m ε hm hconst)
    (norm_cutoff_le S χ j.castSucc x m ε hb hconst) x m fun u q hu hag hq => ?_
  have hqu : ∀ e : Bond (s.sideAt true j.castSucc), e.1 ∈ Compact.ball x m →
      e.tip ∈ Compact.ball x m → chord u e ≤ ε := fun e h1 h2 => by
    have h3 := hq e h1 h2
    unfold chord at h3 ⊢
    rwa [hag h1, hag h2]
  have h1 := cutoff_local (hs := hs) S χ j.castSucc x m ε (mem_ball_self x m) hloc u q hag
  rw [← h1, cutoff_eq_f (hs := hs) S χ j.castSucc x m ε hε u hqu, norm_sub_rev]
  exact hprev u hu fun e h1 h2 => (hqu e h1 h2).trans (by linarith)

/-- **The first step**: the retracted true test against the true one. -/
theorem first_child (hr : r.Valid) (hD : r.ChainInput D)
    (hT : TestBounds D r l i₀ i₁ B C c P F) (hgeo : S.Geometry i₀ i₁ m)
    (hj0 : i₀ = j.castSucc) (hj1 : j.castSucc ≤ i₁) (x : s.LevelSite true j.castSucc)
    (hcp : Coupled D r E j V h) (hcon : Concentrated D r j V ε CT t)
    (hε : 0 < ε) (hκ : 3*ε ≤ min r.t.ε (r.t.τ/2)) (hCT : CT*ε^2 ≤ 1/16) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (hB : 0 < B) (ha : 0 ≤ a) (hla : C*(D.b i₀.val)^P*Real.exp (-c*m) ≤ a)
    {μ : Measure (Level s true j.castSucc)} {e : ℝ}
    (hpin : ∀ (G : Level s true j.castSucc → Tensor s.n l) (M : ℝ), Measurable G → 0 < M →
      (∀ q, ‖G q‖ ≤ M) → (∀ q q', Set.EqOn q q' (Compact.ball x m) → G q = G q') →
      ‖(∫ q, G q ∂Cal.residual D r j V) - ∫ q, G q ∂μ‖ ≤ 2*M*e)
    (G : Level s true j.castSucc → Tensor s.n l)
    (hG1 : ∀ q, cancelGood j.castSucc x m (ε/3) q →
      G q = F j.castSucc x (q ∘ S.retraction j.castSucc x))
    (hG0 : ∀ q, ¬cancelGood j.castSucc x m (ε/3) q → G q = 0) :
    ‖(∫ q, G q ∂μ) - ∫ q, F j.castSucc x q ∂E.reverse.steps j V‖ ≤
      a + 2*B*((2*(m : ℝ)+1)^2 * (h+t)) + 2*B*e := by
  let _ := s.levelNeZero hs true j.castSucc
  obtain ⟨T, hT1, htail⟩ := hcon
  have hle : i₀ ≤ j.castSucc := hj0.le
  have hF := hT j.castSucc hle hj1 x
  set retr := S.retraction j.castSucc x with hretr
  have hg := hgeo j.castSucc hle hj1 x
  have hin : ∀ z, retr z ∈ Compact.ball x m := fun z => (hg z).1
  have hfix : ∀ z ∈ Compact.ball x m, retr z = z := fun z hz => (hg z).2.1 hz
  have hsupp : ∀ q : Level s true j.castSucc,
      (∀ e : Bond (s.sideAt true j.castSucc), e.1 ∈ Compact.ball x m →
        e.tip ∈ Compact.ball x m → chord q e ≤ ε) →
      q ∘ retr ∈ levelSupport D r.t true j.castSucc := fun q hq => by
    refine mem_levelSupport_of_chord hr hD j.castSucc _ fun e => ?_
    refine (chord_retract hin (fun z z' => (hg z).2.2 z') hε.le hq e).trans ?_
    linarith
  have hsmall : ∀ q : Level s true j.castSucc, cancelGood j.castSucc x m (ε/3) q →
      ∀ e : Bond (s.sideAt true j.castSucc), e.1 ∈ Compact.ball x m →
        e.tip ∈ Compact.ball x m → chord q e ≤ ε := fun q hq e h1 h2 =>
    (hq e h1 h2).trans_eq (by ring)
  have hGeq : G = fun q => if cancelGood j.castSucc x m (ε/3) q then
      F j.castSucc x (q ∘ retr) else 0 := by
    funext q
    split
    · next hq => exact hG1 q hq
    · next hq => exact hG0 q hq
  have hGm : Measurable G := by
    rw [hGeq]
    refine Measurable.ite (measurableSet_cancelGood hs _ _ _ _) (hF.1.comp ?_) measurable_const
    exact Measurable.of_eval fun z => measurable_pi_apply (retr z)
  have hGb : ∀ q, ‖G q‖ ≤ B := fun q => by
    by_cases hq : cancelGood j.castSucc x m (ε/3) q
    · rw [hG1 q hq]
      exact (hF.2.1 _ (hsupp q (hsmall q hq))).1
    · rw [hG0 q hq, norm_zero]
      exact hB.le
  have hcomp : ∀ q q' : Level s true j.castSucc, Set.EqOn q q' (Compact.ball x m) →
      q ∘ retr = q' ∘ retr := fun q q' hq => funext fun z => hq (hin z)
  have hGloc : ∀ q q', Set.EqOn q q' (Compact.ball x m) → G q = G q' := fun q q' hq => by
    have hiff : cancelGood j.castSucc x m (ε/3) q ↔ cancelGood j.castSucc x m (ε/3) q' := by
      refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
      unfold chord
      rw [hq h1, hq h2]
    by_cases h1 : cancelGood j.castSucc x m (ε/3) q
    · rw [hG1 q h1, hG1 q' (hiff.1 h1), hcomp q q' hq]
    · rw [hG0 q h1, hG0 q' (mt hiff.2 h1)]
  have h1 := hpin G B hGm hB hGb hGloc
  have h2 : ‖(∫ q, F j.castSucc x q ∂E.reverse.steps j V) - ∫ q, G q ∂Cal.residual D r j V‖ ≤
      a + 2*B*((2*(m : ℝ)+1)^2 * (h+t)) := by
    refine transport hcp hT1 htail hε.le hCT hh ht hB.le ha hF.1 (fun u hu => (hF.2.1 u hu).1)
      hGm hGb x m fun u q hu hag hq => ?_
    have hgood : cancelGood j.castSucc x m (ε/3) q := fun e h1 h2 =>
      (hq e h1 h2).trans_eq (by ring)
    have hqu : ∀ e : Bond (s.sideAt true j.castSucc), e.1 ∈ Compact.ball x m →
        e.tip ∈ Compact.ball x m → chord u e ≤ ε := fun e h1 h2 => by
      have h3 := hq e h1 h2
      unfold chord at h3 ⊢
      rwa [hag h1, hag h2]
    rw [hG1 q hgood, ← hcomp u q hag]
    refine le_trans ?_ hla
    refine hF.2.2 u (u ∘ retr) hu (hsupp u hqu) m fun z hz => ?_
    rw [Finset.mem_coe, Compact.neighbourhood, Finset.mem_filter] at hz
    obtain ⟨-, w, hw, hzw⟩ := hz
    rw [Finset.mem_singleton] at hw
    subst hw
    change u z = u (retr z)
    rw [hfix z (mem_ball_of_siteDist_le hzw)]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (∫ q, G q ∂μ)
    (∫ q, G q ∂Cal.residual D r j V) (∫ q, F j.castSucc x q ∂E.reverse.steps j V)
  rw [norm_sub_rev] at h1 h2
  linarith

end Child

/-- **One step of the recursion.** -/
theorem step {r : Rules} (hr : r.Valid) {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (hD : r.ChainInput D) {E : Reference D true} {l : ℕ} {S : SmoothTests s l}
    {χ : PassProfile 1 2} {mode : Option Bool}
    {child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc}
    {i₀ i₁ : Fin (s.J+1)} {m : ℕ} {ε B C c : ℝ} {P : ℕ} {F : TensorTests s l}
    (hF : TestPropagation r E mode child l i₀ i₁ F) (hT : TestBounds D r l i₀ i₁ B C c P F)
    (hgeo : S.Geometry i₀ i₁ m) (hrec : S.Recursive D r χ mode child i₀ i₁ m ε F)
    (hreg : S.Regular hs mode i₀ i₁ m ε B)
    (hε : 0 < ε) (hκ : 3*ε ≤ min r.t.ε (r.t.τ/2)) (hB : 0 < B)
    (j : Fin s.J) (hj0 : i₀ ≤ j.castSucc) (hj1 : j.succ ≤ i₁)
    (hg : (s.grid hs true j).Legal) (hL : 10 ≤ (s.grid hs true j).L)
    {h t CT a e : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (hCT : CT*ε^2 ≤ 1/16) (ha : 0 ≤ a)
    (he : 0 ≤ e)
    (facts : ∀ V, V ∈ levelSupport D r.t true j.succ → (∀ b, chord V b ≤ 3*ε) →
      Coupled D r E j V h ∧ Concentrated D r j V ε CT t)
    (hprev : j.castSucc ≠ i₀ → i₀ < j.castSucc ∧ ∀ x u,
      u ∈ levelSupport D r.t true j.castSucc → cancelGood j.castSucc x m ε u →
      ‖S.f j.castSucc x u - F j.castSucc x u‖ ≤ a)
    (hfirst : j.castSucc = i₀ → C*(D.b i₀.val)^P*Real.exp (-c*m) ≤ a ∧
      ∀ V, V ∈ levelSupport D r.t true j.succ →
      ∀ (y : s.LevelSite true j.succ) (x : s.LevelSite true j.castSucc),
        (s.grid hs true j).index x = y →
      ∀ (G : Level s true j.castSucc → Tensor s.n l) (M : ℝ), Measurable G → 0 < M →
        (∀ q, ‖G q‖ ≤ M) → (∀ q q', Set.EqOn q q' (Compact.ball x m) → G q = G q') →
        ‖(∫ q, G q ∂Cal.residual D r j V) - ∫ q, G q ∂pinned D r j (Compact.ball y (m/2)) V
          (fun x => (D.laws true).centres j V x.val)‖ ≤ 2*M*e)
    (y : s.LevelSite true j.succ) (V : Level s true j.succ)
    (hV : V ∈ levelSupport D r.t true j.succ) (hgood : cancelGood j.succ y m ε V) :
    ‖S.f j.succ y V - F j.succ y V‖ ≤
      a + C*(D.b i₀.val)^P*Real.exp (-c*m) + 2*B*e + 2*B*((2*(m : ℝ)+1)^2 * (h+t)) := by
  let _ := s.levelNeZero hs true j.succ
  let _ := s.levelNeZero hs true j.castSucc
  have hsucc : i₀ ≤ j.succ := hj0.trans Fin.castSucc_lt_succ.le
  set retr := S.retraction j.succ y with hretr
  have hg1 := hgeo j.succ hsucc hj1 y
  have hin : ∀ z, retr z ∈ Compact.ball y m := fun z => (hg1 z).1
  set V' : Level s true j.succ := V ∘ retr with hV'def
  have hV'3 : ∀ b, chord V' b ≤ 3*ε :=
    chord_retract hin (fun z z' => (hg1 z).2.2 z') (by positivity) hgood
  have hV' : V' ∈ levelSupport D r.t true j.succ :=
    mem_levelSupport_of_chord hr hD j.succ V' fun b => (hV'3 b).trans hκ
  have hloc : ‖F j.succ y V - F j.succ y V'‖ ≤ C*(D.b i₀.val)^P*Real.exp (-c*m) := by
    refine (hT j.succ hsucc hj1 y).2.2 V V' hV hV' m fun z hz => ?_
    rw [Finset.mem_coe, Compact.neighbourhood, Finset.mem_filter] at hz
    obtain ⟨-, w, hw, hzw⟩ := hz
    rw [Finset.mem_singleton] at hw
    subst hw
    exact congrArg V ((hg1 z).2.1 (mem_ball_of_siteDist_le hzw)).symm
  obtain ⟨hcp, hcon⟩ := facts V' hV' hV'3
  set W := a + 2*B*((2*(m : ℝ)+1)^2 * (h+t)) + 2*B*e with hW
  have hW0 : 0 ≤ W := by positivity
  have hmain : ‖S.f j.succ y V - F j.succ y V'‖ ≤ W := by
    have hrec' := hrec j hj0 hj1 y V hgood
    have hprop := hF.2.2 j hj0 hj1 y V' hV'
    have key : ∀ x : s.LevelSite true j.castSucc, (s.grid hs true j).index x = y →
        ‖(∫ q, (if j.castSucc = i₀ then
            if cancelGood j.castSucc x m (ε/3) q then
              F j.castSucc x (q ∘ S.retraction j.castSucc x)
            else 0
          else S.cutoff hs χ j.castSucc x m ε q)
          ∂(if j.castSucc = i₀ then
            pinned D r j (Compact.ball y (m/2)) V' (fun x => (D.laws true).centres j V' x.val)
          else Cal.residual D r j V')) -
          ∫ q, F j.castSucc x q ∂E.reverse.steps j V'‖ ≤ W := by
      intro x hx
      by_cases hj : j.castSucc = i₀
      · simp only [ite_eq_left hj]
        obtain ⟨hla, hpin⟩ := hfirst hj
        exact first_child hr hD hT hgeo hj.symm (Fin.castSucc_lt_succ.le.trans hj1) x hcp hcon
          hε hκ hCT hh ht hB ha hla (hpin V' hV' y x hx) _ (fun q hq => ite_eq_left hq)
          fun q hq => ite_eq_right hq
      · simp only [ite_eq_right hj]
        obtain ⟨hlt, hp⟩ := hprev hj
        refine (later_child hT hreg hlt (Fin.castSucc_lt_succ.le.trans hj1) x hcp hcon hε
          hCT hh ht hB.le ha (hp x)).trans ?_
        have : 0 ≤ 2*B*e := by positivity
        linarith
    rcases mode with _ | (_ | _)
    · rw [hrec', hprop]
      exact key (child j y) (hF.1 rfl j y)
    · rw [hrec', hprop]
      exact norm_average_sub_le j _ _ y hW0 key
    · rw [hrec', hprop]
      exact norm_bumpAverage_sub_le j hr.2.2.2.1 hg hL _ _ y hW0 key
  have h1 := norm_sub_le_norm_sub_add_norm_sub (S.f j.succ y V) (F j.succ y V') (F j.succ y V)
  rw [norm_sub_rev] at hloc
  linarith

end SigmaModel.CalCancelLocalisation
