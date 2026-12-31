module

public import SigmaModel.Proofs.Cal.ForwardCompose.Coupling
public import SigmaModel.Proofs.Cal.ForwardCompose.Error
public import SigmaModel.Proofs.Cal.ForwardCompose.Markov
public import SigmaModel.Proofs.Cal.ForwardCompose.Numbers

/-!
# `CalForwardCompose`: the composition over the levels, P2:L4642–4649

Every stage of the forward experiment is a local function of its input and of seeds on the
coarser grid. The composition with independent seeds has the law of the run, because the levels
form a Markov chain. For each request the microscopic spins outside its retained region are drawn
afresh given the retained ones, and the seeds are shared on the regions around the request and
fresh elsewhere. Disjoint retained regions give disjoint shared seeds, hence conditional
independence, and the two runs differ on the request only at some first stage.

The radius at depth `k` is `M ⌈t⌉ (1+k)²`, the constant `M` depending on the strength `H`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalForwardCompose

open Compact Stiff Cal

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
  [∀ i : Fin (s.J+1), NeZero (s.sideAt ref i)]

/-- The stages of a run with one common type of seeds. -/
private theorem exists_stages (E : Reference D ref) [IsProbabilityMeasure E.P] {C c : ℝ} {P : ℕ}
    (hF : ForwardStages E C c P) :
    let r₀ := fun i : Fin (s.J+1) => ⌈C*(1+Real.log (D.b i.val))^P⌉₊
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ) (_ : IsProbabilityMeasure ν)
      (S : Stages s.J (Level s ref 0) (Level s ref) (s.LevelSite ref)
        (VArray s ref (Fin.last s.J)) Θ),
      ((E.P.map Run.q).prod (Measure.pi fun _ : s.LevelSite ref 0 => ν)).map
          (fun p => (p.1, S.init p)) = E.P.map (fun z => (z.q, z.v 0)) ∧
      (∀ i : Fin s.J,
        ((E.P.map (Run.v i.castSucc)).prod (Measure.pi fun _ : s.LevelSite ref i.succ => ν)).map
          (fun p => (p.1, S.step i p)) = E.P.map (fun z => (z.v i.castSucc, z.v i.succ))) ∧
      ((E.P.map (Run.v (Fin.last s.J))).prod
          (Measure.pi fun _ : s.LevelSite ref (Fin.last s.J) => ν)).map
          (fun p => (p.1, S.term p)) = E.P.map (fun z => (z.v (Fin.last s.J), z.ω)) ∧
      Coupled (R := s.sideAt ref (0 : Fin (s.J+1))) (fun x : s.LevelSite ref 0 => x)
        (fun x : s.LevelSite ref 0 => {x}) S.init
        ((E.P.map Run.q).prod (Measure.pi fun _ => ν)) C c (r₀ 0) ∧
      (∀ i : Fin s.J, Coupled (R := s.sideAt ref i.succ)
        (fun x : s.LevelSite ref i.castSucc => par s hs ref i x)
        (fun x : s.LevelSite ref i.succ => {x}) (S.step i)
        ((E.P.map (Run.v i.castSucc)).prod (Measure.pi fun _ => ν)) C c (r₀ i.castSucc)) ∧
      Coupled (R := s.sideAt ref (Fin.last s.J))
        (fun x : s.LevelSite ref (Fin.last s.J) => x)
        (fun y : Site (s.sideAt ref (Fin.last s.J)/s.mesh) (s.sideAt ref (Fin.last s.J)/s.mesh) =>
          incident (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) y) S.term
        ((E.P.map (Run.v (Fin.last s.J))).prod (Measure.pi fun _ => ν)) C c
        (r₀ (Fin.last s.J)) := by
  intro r₀
  obtain ⟨hinit, hsteps, hterm⟩ := hF
  obtain ⟨Θ0, _, ν0, F0, _, hF0, hlaw0, hco0⟩ := hinit
  choose Θs mΘs νs Fs hνs hFs hlaws hcos using hsteps
  obtain ⟨ΘT, _, νT, FT, _, hFT, hlawT, hcoT⟩ := hterm
  have hv (j : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := ref) j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  have hq : Measurable (Run.q (s := s) (ref := ref)) := measurable_fst.comp measurable_fst
  have hω : Measurable (Run.ω (s := s) (ref := ref)) := measurable_fst.comp measurable_snd
  have prob {β : Type} [MeasurableSpace β] (f : Run s ref → β) (hf : Measurable f) :
      IsProbabilityMeasure (E.P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have p0 := prob _ (hq.prodMk (hv 0))
  have ps (i : Fin s.J) := prob _ ((hv i.castSucc).prodMk (hv i.succ))
  have pT := prob _ ((hv (Fin.last s.J)).prodMk hω)
  have e0 : (E.P.map (fun z => (z.q, z.v 0))).map Prod.fst = E.P.map Run.q := by
    rw [Measure.map_map measurable_fst (hq.prodMk (hv 0))]
    rfl
  have es (i : Fin s.J) : (E.P.map (fun z => (z.v i.castSucc, z.v i.succ))).map Prod.fst
      = E.P.map (Run.v i.castSucc) := by
    rw [Measure.map_map measurable_fst ((hv _).prodMk (hv _))]
    rfl
  have eT : (E.P.map (fun z => (z.v (Fin.last s.J), z.ω))).map Prod.fst
      = E.P.map (Run.v (Fin.last s.J)) := by
    rw [Measure.map_map measurable_fst ((hv _).prodMk hω)]
    rfl
  set ν : Measure (Θ0 × (∀ i, Θs i) × ΘT) := ν0.prod ((Measure.pi νs).prod νT) with hν
  have φs (i : Fin s.J) : MeasurePreserving (fun w : Θ0 × (∀ i, Θs i) × ΘT => w.2.1 i) ν (νs i) :=
    (measurePreserving_eval νs i).comp (measurePreserving_fst.comp measurePreserving_snd)
  obtain ⟨G0, hG0, l0, c0⟩ := localStage_transport (ν' := ν)
    (measurePreserving_fst (μ := ν0) (ν := (Measure.pi νs).prod νT)) hF0 hlaw0 hco0
  choose Gs hGs ls cs using fun i => localStage_transport (ν' := ν) (φs i) (hFs i) (hlaws i)
    (hcos i)
  obtain ⟨GT, hGT, lT, cT⟩ := localStage_transport (ν' := ν)
    (measurePreserving_snd.comp (measurePreserving_snd (μ := ν0) (ν := (Measure.pi νs).prod νT)))
    hFT hlawT hcoT
  rw [e0] at l0 c0
  rw [eT] at lT cT
  refine ⟨_, inferInstance, ν, inferInstance, ⟨G0, Gs, GT, hG0, hGs, hGT⟩, l0, fun i => ?_, lT,
    c0, fun i => ?_, cT⟩
  · have h := ls i
    rwa [es i] at h
  · have h := cs i
    rwa [es i] at h

/-- A site whose ancestor lies in a region of the request belongs to the retained region. -/
private theorem mem_retained (hg : ∀ i : Fin s.J, GoodGrid (s.grid hs ref i)) (hL : 10 ≤ s.L)
    (A : Finset (Site (s.sideAt ref (Fin.last s.J)/s.mesh)
      (s.sideAt ref (Fin.last s.J)/s.mesh)))
    (ρ : ℕ → ℕ) {Q radius : ℕ} (hρ : ∀ k, ρ k ≤ Q * 4 ^ k) (hr : 2 * (2 * Q + 12) + 7 ≤ radius)
    (i : Fin (s.J+1)) (x : s.LevelSite ref 0)
    (hx : Cal.ancestor s ref 0 i x ∈ region s hs ref
      (incidentSet (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) A) ρ i) :
    x ∈ retained s hs ref A radius := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h := region_top s hs ref hg _ ρ hL hρ hr i _ hx
  rwa [top_ancestor s hs ref hg] at h

/-- The sum of the errors for the radii `M ⌈t⌉ (1+k)²`. -/
private theorem sum_need_le (hg : ∀ i : Fin s.J, GoodGrid (s.grid hs ref i)) (hL : 10 ≤ s.L)
    (hK : 0 < s.mesh)
    (A : Finset (Site (s.sideAt ref (Fin.last s.J)/s.mesh)
      (s.sideAt ref (Fin.last s.J)/s.mesh)))
    {C c t : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ t) (M : ℕ) (hM : 0 < M)
    (hβ : 2 * Real.log s.L + 3 ≤ c * M) (ρ : ℕ → ℕ)
    (hρ : ∀ k, ρ k = M * ⌈t⌉₊ * (1 + k) ^ 2) :
    (∑ i : Fin (s.J+1), C * (need s hs ref (incidentSet (R := s.sideAt ref (Fin.last s.J))
        (K := s.mesh) A) ρ i).card * Real.exp (-c*ρ (s.J - i.val))) +
      C * (incidentSet (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) A).card
        * Real.exp (-c*ρ 0)
      ≤ C * (4*(2*(s.mesh : ℝ)+1)^2) * (2*(9*(4*(M : ℝ)+12))^2+1) * A.card * Real.exp (-t) := by
  set I := incidentSet (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) A with hI
  have hm : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  have hm2 : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
    have := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
    linarith
  have hm1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hρ4 : ∀ k, ρ k ≤ M * ⌈t⌉₊ * 4 ^ k := fun k =>
    (hρ k).le.trans (Nat.mul_le_mul_left _ (sq_one_add_le_four_pow k))
  have hρ1 : 1 ≤ ρ 0 := by
    rw [hρ]
    exact Nat.mul_pos (Nat.mul_pos hM hm1) (by norm_num)
  have hcard : (I.card : ℝ) ≤ 4*(2*(s.mesh : ℝ)+1)^2 * A.card := by
    exact_mod_cast card_incidentSet_le hK A
  have hN : (2 : ℝ) * ((M * ⌈t⌉₊ : ℕ) : ℝ) + 12 ≤ (4*(M : ℝ)+12) * t := by
    have := mul_le_mul_of_nonneg_left hm2 (show (0 : ℝ) ≤ M from M.cast_nonneg)
    push_cast
    nlinarith
  have hn (i : Fin (s.J+1)) : ((need s hs ref I ρ i).card : ℝ)
      ≤ I.card * (9*(4*(M : ℝ)+12) * t * (s.L : ℝ) ^ (s.J - i.val)) ^ 2 := by
    have h1 : (need s hs ref I ρ i).card ≤ (region s hs ref I ρ i).card := by
      rw [region_eq]
      exact Finset.card_le_card (subset_neighbourhood _ _)
    have h2 := h1.trans (card_region_le s hs ref hg I ρ hL hρ4 hρ1 i)
    have h3 : ((need s hs ref I ρ i).card : ℝ) ≤ I.card *
        (9 * (2 * ((M * ⌈t⌉₊ : ℕ) : ℝ) + 12) * (s.L : ℝ) ^ (s.J - i.val)) ^ 2 := by
      exact_mod_cast h2
    refine h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
      (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hN (by norm_num)
  have h := total_le s.J (C₁ := C) (t := t) (m := ⌈t⌉₊) (β := c * M) (L := s.L)
    (E := 9*(4*(M : ℝ)+12)) (a := I.card) hC ht hm (by exact_mod_cast (by omega : 1 ≤ s.L)) hβ
    (Nat.cast_nonneg _) (fun i => (need s hs ref I ρ i).card) I.card hn le_rfl
    (fun i => c * ρ (s.J - i.val)) (c * ρ 0)
    (fun i => by rw [hρ]; push_cast; ring) (by rw [hρ]; push_cast; ring_nf; exact le_rfl)
  simp only [neg_mul]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC)
    (show (0 : ℝ) ≤ 2*(9*(4*(M : ℝ)+12))^2+1 by positivity)
  exact h'.trans_eq (by ring)

end SigmaModel.CalForwardCompose

namespace SigmaModel

open Compact Stiff Cal CalForwardCompose

theorem CalForwardCompose.proof : CalForwardCompose.Stmt := by
  intro r hr C₁ c₁ P hC₁ hc₁
  refine ⟨1, le_rfl, fun H hH => ?_⟩
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, C₁ * ((P + 1 : ℝ) ^ P * (max 1 r.CL * (H + 1))) ≤ M ∧
      2 * Real.log r.L + 3 ≤ c₁ * M := by
    obtain ⟨M, hM⟩ := exists_nat_ge (max (C₁ * ((P + 1 : ℝ) ^ P * (max 1 r.CL * (H + 1))))
      ((2 * Real.log r.L + 3) / c₁))
    refine ⟨M, (le_max_left _ _).trans hM, ?_⟩
    rw [mul_comm c₁]
    exact (div_le_iff₀ hc₁).mp ((le_max_right _ _).trans hM)
  have hM : 0 < M := by
    have h1 : (0 : ℝ) < max 1 r.CL := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : (0 : ℝ) < H + 1 := by linarith
    exact_mod_cast (show (0 : ℝ) < M from lt_of_lt_of_le (by positivity) hM1)
  refine ⟨max (8 * (M : ℝ) + 31) (C₁ * (4*(2*(r.t.mesh : ℝ)+1)^2) * (2*(9*(4*(M : ℝ)+12))^2+1)),
    1, lt_of_lt_of_le (by positivity) (le_max_left _ _), one_pos, ?_⟩
  intro s hs D hsH ref E hE hF m A t ht X B
  set C := max (8 * (M : ℝ) + 31)
    (C₁ * (4*(2*(r.t.mesh : ℝ)+1)^2) * (2*(9*(4*(M : ℝ)+12))^2+1)) with hCdef
  have : ∀ i : Fin (s.J+1), NeZero (s.sideAt ref i) := fun i => s.levelNeZero hs ref i
  have hC : r.ChainInput D := hE.1
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  obtain ⟨-, hL, hmesh, -, -, -, -, -, hobs, hclock, -⟩ := id hC
  obtain ⟨-, -, hHb, -, hbb, -⟩ := hclock
  have hL10 : 10 ≤ s.L := hL ▸ hr.2.1
  have hg : ∀ i : Fin s.J, GoodGrid (s.grid hs ref i) := fun i => by
    have h := (hobs ref i).1
    exact ⟨hL10, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hK : 0 < s.mesh := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmesh2, -⟩ := hr
    omega
  -- the radii
  let ρ : ℕ → ℕ := fun k => M * ⌈t⌉₊ * (1 + k) ^ 2
  have hρ4 : ∀ k, ρ k ≤ M * ⌈t⌉₊ * 4 ^ k := fun k =>
    Nat.mul_le_mul_left _ (sq_one_add_le_four_pow k)
  have hm1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hrad : 2 * (2 * (M * ⌈t⌉₊) + 12) + 7 ≤ ⌈C * t⌉₊ := by
    have hm2 : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
      have := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
      linarith
    have h1 : (8 * (M : ℝ) + 31) * t ≤ C * t :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hm2 (show (0 : ℝ) ≤ M from M.cast_nonneg)
    have h3 : (2 * (2 * ((M : ℝ) * ⌈t⌉₊) + 12) + 7) ≤ ⌈C * t⌉₊ := by
      refine le_trans ?_ (Nat.le_ceil _)
      nlinarith
    exact_mod_cast h3
  have hr₀ (i : Fin (s.J+1)) (k : ℕ) (hk : s.J - i.val ≤ k + 1) :
      ⌈C₁ * (1 + Real.log (D.b i.val)) ^ P⌉₊ ≤ ρ k := by
    have hi : i.val ≤ s.J := by omega
    have hH1 : 1 ≤ s.H := hsH ▸ hH
    exact radius_le P M (M * ⌈t⌉₊) k (CL := r.CL) (H := H) (d := ((s.J - i.val : ℕ) : ℝ)) hC₁.le
      hH (hH1.trans (hHb _ hi)) (hsH ▸ (hbb _ hi).2.2) (Nat.cast_nonneg _) (by exact_mod_cast hk)
      hM1 (Nat.le_mul_of_pos_right _ hm1)
  -- the composed stages
  obtain ⟨Θ, _, ν, _, S, h0, hstep, hterm, c0, cstep, cterm⟩ := exists_stages E hF
  have hv (j : Fin (s.J+1)) : Measurable (Run.v (s := s) (ref := ref) j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  have hq : Measurable (Run.q (s := s) (ref := ref)) := measurable_fst.comp measurable_fst
  have hω : Measurable (Run.ω (s := s) (ref := ref)) := measurable_fst.comp measurable_snd
  have : IsProbabilityMeasure (E.P.map Run.q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  have : Nonempty (Run s ref) := nonempty_of_isProbabilityMeasure E.P
  have : Nonempty (Level s ref 0) := this.map Run.q
  have hlaw := S.law_chain ν E.P Run.q Run.v Run.ω hq hv hω h0 hstep hterm
    (level_markov hr hC E hE) (terminal_markov E hE)
  obtain ⟨app, happ, happm⟩ := exists_run_noise E hE
  set Ψ : Level s ref 0 × (Coord (s.LevelSite ref) → Θ) →
      Core s ref × VArray s ref (Fin.last s.J) :=
    fun p => ((p.1, S.chain p.1 p.2), S.out p.1 p.2) with hΨdef
  have hΨ : Measurable Ψ :=
    (measurable_fst.prodMk (Measurable.of_eval fun i => S.measurable_chain i)).prodMk
      S.measurable_out
  have happ' : Measurable fun p : (Core s ref × VArray s ref (Fin.last s.J)) × unitInterval =>
      (p.1.1, (p.1.2, app p.1.1 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      (happ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  let Γ : (Level s ref 0 × (Coord (s.LevelSite ref) → Θ)) × unitInterval → Run s ref :=
    fun p => ((Ψ p.1).1, ((Ψ p.1).2, app (Ψ p.1).1 p.2))
  have hΓ : Measurable Γ := happ'.comp (hΨ.prodMap measurable_id)
  have hΓP : (((E.P.map Run.q).prod (Stages.seeds (s.LevelSite ref) ν)).prod volume).map Γ
      = E.P := by
    have h1 : (((E.P.map Run.q).prod (Stages.seeds (s.LevelSite ref) ν)).prod
          (volume : Measure unitInterval)).map (Prod.map Ψ id)
        = (E.P.map (fun z => (z.1, z.ω))).prod volume := by
      rw [← Measure.map_prod_map _ _ hΨ measurable_id, Measure.map_id, hΨdef, hlaw]
      rfl
    have h2 := Measure.map_map (μ := ((E.P.map Run.q).prod
      (Stages.seeds (s.LevelSite ref) ν)).prod (volume : Measure unitInterval))
      happ' (hΨ.prodMap measurable_id)
    rw [h1, happm] at h2
    exact h2.symm
  -- the coupling
  let I := fun a => incidentSet (R := s.sideAt ref (Fin.last s.J)) (K := s.mesh) (A a)
  let shared : Fin m → Set (Coord (s.LevelSite ref)) := fun a =>
    {c | Sum.elim (fun z => z.2 ∈ region s hs ref (I a) ρ z.1)
      (fun z => z ∈ region s hs ref (I a) ρ (Fin.last s.J)) c}
  obtain ⟨κ, K, μ, hκ, hK', hμ, hfst, hcomp, hmarg, hres, hind, hlast⟩ :=
    exists_coupling S ν E.P Run.q hq Run.ω hω Γ hΓ hΓP (fun _ => rfl) (fun _ => rfl) m
      (B := fun a => B a → Sph s.n) (R := X) (fun a q x => q x.val)
      (fun a => Measurable.of_eval fun x => measurable_pi_apply _) (fun a w x => w x.val)
      (fun a => Measurable.of_eval fun x => measurable_pi_apply _) shared
  have hmem (a : Fin m) (i : Fin (s.J+1)) (x : s.LevelSite ref 0)
      (hx : Cal.ancestor s ref 0 i x ∈ region s hs ref (I a) ρ i) : x ∈ B a :=
    mem_retained hg hL10 (A a) ρ hρ4 hrad i x hx
  refine ⟨κ, K, μ, hκ, hK', hμ, hfst, hcomp, hmarg,
    fun a q q' h => hres a q q' (funext fun x => h x.2), fun J hJ => hind J fun a ha b hb hab =>
      Set.disjoint_left.mpr ?_, fun a => ⟨(hlast a).1, (hlast a).2 _ ?_⟩⟩
  · have key (i : Fin (s.J+1)) (z : s.LevelSite ref i) (h1 : z ∈ region s hs ref (I a) ρ i)
        (h2 : z ∈ region s hs ref (I b) ρ i) : False := by
      obtain ⟨x, hx⟩ := ancestor_surjective s hs ref hg i z
      exact Finset.disjoint_left.mp (hJ a ha b hb hab) (hmem a i x (hx ▸ h1)) (hmem b i x (hx ▸ h2))
    rintro (⟨i, z⟩ | z) h1 h2
    · exact key i z h1 h2
    · exact key _ z h1 h2
  intro Ξ _ N _ x x' w w' hxw hxw' hl hl' hin hsh
  have hmarg' (i : Fin (s.J+1)) : ((E.P.map Run.q).prod (Stages.seeds (s.LevelSite ref) ν)).map
      (fun p => S.chain p.1 p.2 i) = E.P.map (Run.v i) := by
    have hi : Measurable fun y : (Level s ref 0 × (∀ i, Level s ref i)) ×
        VArray s ref (Fin.last s.J) => y.1.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have h := congrArg (Measure.map fun y => y.1.2 i) hlaw
    rw [Measure.map_map hi hΨ, Measure.map_map hi
      ((hq.prodMk (Measurable.of_eval hv)).prodMk hω)] at h
    exact h
  have h := mismatch_le (hs := hs) S ν (E.P.map Run.q) C₁ c₁
    (fun i => ⌈C₁ * (1 + Real.log (D.b i.val)) ^ P⌉₊) ρ (fun i => E.P.map (Run.v i)) hmarg' c0
    cstep cterm (hr₀ 0 s.J (by simp)) (fun i => hr₀ _ _ (by simp only [Fin.val_castSucc]; omega))
    (hr₀ _ 0 (by simp)) (A a) N x x' w w' hxw hxw' hl hl'
    (hin.mono fun ξ hξ z hz => (congrFun hξ ⟨z, hmem a 0 z (by rwa [ancestor_zero])⟩).symm)
    (fun ξ i z hz => hsh ξ (.inl ⟨i, z⟩) hz)
    (fun ξ z hz => hsh ξ (.inr z) (by
      change z ∈ region s hs ref (I a) ρ (Fin.last s.J)
      rw [region_eq, need_last]
      exact subset_neighbourhood _ _ hz))
  have hsum := sum_need_le (hs := hs) (ref := ref) hg hL10 hK (A a) hC₁.le ht M hM
    (by rw [hL]; exact hM2) ρ (fun _ => rfl)
  have hbound : C₁ * (4*(2*(s.mesh : ℝ)+1)^2) * (2*(9*(4*(M : ℝ)+12))^2+1) * (A a).card
      * Real.exp (-t) ≤ C * (A a).card * Real.exp (-1*t) := by
    have e : (s.mesh : ℝ) = r.t.mesh := by rw [hmesh]
    rw [e, neg_one_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  refine le_trans (le_of_eq (congrArg N.real (Set.ext fun ξ => ?_))) (h.trans (hsum.trans hbound))
  change (fun y : A a => S.out (x ξ) (w ξ) y.val) ≠ (fun y : A a => S.out (x' ξ) (w' ξ) y.val)
    ↔ ∃ y ∈ A a, S.out (x ξ) (w ξ) y ≠ S.out (x' ξ) (w' ξ) y
  simp only [ne_eq, funext_iff, Subtype.forall, not_forall, exists_prop]

end SigmaModel
