module

public import SigmaModel.Proofs.Stiff.ClockFirstHistory.Sources
public import SigmaModel.Proofs.Stiff.ClockFirstHistory.Stage
public import SigmaModel.Proofs.Hist.WideIncrement.Proof
public import SigmaModel.Proofs.Hist.RetainedMatch.Main
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.Rotation.Proof
public import SigmaModel.Proofs.Hist.Symmetry.Proof

/-!
# `ClockFirstHistory`: the histories of the first stage

P2:L2440–2463, L2817, L2895, L2993. Positivity is `HistoryNormalisation`, smoothness
`HistoryPartitionSmooth`, the invariances `HistoryRotation` and `HistorySymmetry`, the bounds of
the jets `HistoryLogDecay` and `HistoryLogAgreement`, and the increments `HistoryWideIncrement`
with `HistoryRetainedMatch`, all at the incoming rate 1. So the rate does not depend on the rules.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff

namespace SigmaModel

open ClockFirstHistory in
theorem ClockFirstHistory.proof : ClockFirstHistory.Stmt := by
  intro d hd2
  obtain ⟨v₁, hv₁, hD⟩ := logDecay 1 one_pos
  obtain ⟨v₂, hv₂, hA⟩ := logAgreement 1 one_pos
  obtain ⟨v₃, hv₃, hW⟩ := HistoryWideIncrement.proof 1 one_pos
  obtain ⟨_, _, hRet⟩ := HistoryRetainedMatch.proof 1 one_pos
  refine ⟨min v₁ (min (v₂/2) v₃), lt_min hv₁ (lt_min (half_pos hv₂) hv₃), ?_⟩
  intro r _ _ hC hcD hcP l₀
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hD⟩ :=
    hD (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hcD hcP
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, _, hA⟩ :=
    hA (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hcD hcP
  obtain ⟨Br, Qr, br, _, _, hRet⟩ :=
    hRet (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hcD hcP
  obtain ⟨Bw, cw, Qw, bw, hBr, hQr, hBw, hcw, _, hW⟩ :=
    hW (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hcD hcP (max Br l₀) Qr
  set v := min v₁ (min (v₂/2) v₃) with hv
  set C := max B₁ (max (B₂ * Real.exp (v₂/2)) Bw) with hCdef
  set c := min c₁ (min c₂ cw) with hcdef
  have hC0 : 0 < C := hB₁.trans_le (le_max_left _ _)
  refine ⟨C, c, max b₁ (max b₂ (max br bw)), hC0, lt_min hc₁ (lt_min hc₂ hcw),
    hb₁.trans (le_max_left _ _), ?_⟩
  intro β hβ R R' _ _ hR hR' N N' hpair
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨hβ1, hβ2, hβr, hβw⟩ := hβ
  have hβ0 : 0 ≤ β := zero_le_one.trans (hb₁.trans hβ1)
  -- one stage
  have stage : ∀ (S : ℕ) [NeZero S], 3 ≤ S →
      ∀ M : MarkedStage (Site S S) Empty (Site S S) (InitialLabel S) (d+1), r.First β M →
      (letI := M.order; Hist.Incoming M.data r.Cmove r.Pmove 1 r.s₀) →
      InitialHistoryBound r.t.τ β C c v (endZ M) := by
    intro S _ hS M hM hin
    let := M.order
    obtain ⟨hp, hs⟩ := hM.rules
    obtain ⟨hblock, -, hchart, -, hout, hen, hcut, -⟩ := hM.step
    have hb : M.data.b = β := hM.strength
    have hsmooth : SmoothOn (M.data.Z ∅) Set.univ := hchart ▸
      ((HistoryPartitionSmooth.proof (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath hC hcD hcP S hS
        _ _ _ M.data hp hs).1 ∅ MeasurableSet.empty).1
    have hpos : ∀ q, 0 < M.data.Z ∅ (spinState q) := fun q =>
      one_pos.trans_le ((HistoryNormalisation.proof (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath hC
        hcD hcP S hS _ _ _ M.data hp hs ∅ MeasurableSet.empty).2.2.2.2.2 _
        (by rw [hchart]; trivial)).2.1
    refine history_bound M.data hblock hchart hsmooth hpos (B₁ := B₁) (c₁ := c₁) (v₁ := v₁)
      (B₂ := B₂) (c₂ := c₂) (v₂ := v₂) (fun a q _ => ?_) ?_ ?_ hb hβ0
      (le_max_left _ _) hB₂.le ((le_max_left _ _).trans (le_max_right _ _)) hC0.le
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) hv₂.le
    · have hrot := HistoryRotation.proof (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath hC hcD hcP S
        hS _ _ _ M.data hp hs hM.inputs.rotation a
        (fun z => by simp [hchart])
        (fun z => by
          simp only [hout, Set.mem_ofPred_eq, ChainConditional.ecut_rotate])
        (fun z _ => by simp only [hen, CalScalarBump.torusEnergy_rot])
        (fun z w _ => by simp only [hcut])
      have h := (hrot.2 (spinState q) (by rw [hchart]; trivial)).1
      have he : (rotConfig a (spinState q).1, rotConfig a (spinState q).2) =
          (spinState (rotConfig a q) : State (Site S S) Empty (d+1)) :=
        Prod.ext rfl (funext fun e => e.elim)
      exact (congrArg (M.data.Z ∅) he).symm.trans h
    · exact hD S hS _ _ _ M.data (hb.symm ▸ hβ1) hp hs hin ∅ MeasurableSet.empty
    · exact fun r₀ hr₀ r₁ hr₁ =>
        hA S hS _ _ _ M.data (hb.symm ▸ hβ2) hp hs hin ∅ MeasurableSet.empty r₀ hr₀ r₁ hr₁
  -- two stages
  have incr : ∀ (S S' : ℕ) [NeZero S] [NeZero S'], 3 ≤ S → 3 ≤ S' →
      ∀ (M : MarkedStage (Site S S) Empty (Site S S) (InitialLabel S) (d+1))
        (M' : MarkedStage (Site S' S') Empty (Site S' S') (InitialLabel S') (d+1)),
      r.First β M → r.First β M' →
      (letI := M.order; Hist.Incoming M.data r.Cmove r.Pmove 1 r.s₀) →
      (letI := M'.order; Hist.Incoming M'.data r.Cmove r.Pmove 1 r.s₀) →
      ∀ same : Bool, r.FirstMatch l₀ same M M' →
      (letI := M.order; letI := M'.order; same = true → M.data.cap = M'.data.cap) →
      IncrementMatch same r.t.τ (C * Real.exp (-c * β)) v 0
        (fun q => Real.log (endZ M q)) (fun q => Real.log (endZ M' q)) := by
    intro S S' _ _ hS hS' M M' hM hM' hin hin' same hmatch hcap
    let := M.order
    let := M'.order
    obtain ⟨hp, hs⟩ := hM.rules
    obtain ⟨hp', hs'⟩ := hM'.rules
    obtain ⟨hblock, -, hchart, -⟩ := hM.step
    obtain ⟨hblock', -, hchart', -⟩ := hM'.step
    have hb : M.data.b = β := hM.strength
    have hb' : M'.data.b = M.data.b := hM'.strength.trans hb.symm
    refine increment_match M.data M'.data hblock hblock' hchart hchart' (B := Bw) (c₀ := cw)
      (v₀ := v₃) ?_ hβ0 ((le_max_right _ _).trans (le_max_right _ _)) hC0.le
      ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
    intro A A' l hA₀ m hm p r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' h1 h2 h3 h4
    obtain ⟨henergy, hrules⟩ := hmatch A A' l hA₀ m hm p
    have hlog : 1 ≤ 1 + Real.log M.data.b := by
      have := Real.log_nonneg (show 1 ≤ M.data.b by rw [hb]; exact hb₁.trans hβ1)
      linarith
    have key := hW S hS _ _ _ M.data (hb.symm ▸ hβw) hp hs hin S' hS' _ _ _ M'.data hb' hp'
      hs' hin' A A' l hA₀ m
      (fun h => hcap (hm ▸ h)) p henergy ∅ ∅ MeasurableSet.empty MeasurableSet.empty
      (fun hmargin => by
        have hBlog : Bw ≤ logarithmic Bw Qw M.data.b :=
          le_mul_of_one_le_right hBw.le (one_le_pow₀ hlog)
        have hl₀ : l₀ ≤ l := by
          have h5 : (l₀ : ℝ) ≤ l := by
            have h6 : (0 : ℝ) ≤ r.s₀ := Nat.cast_nonneg _
            have h7 := (le_max_right Br (l₀ : ℝ)).trans hBr
            linarith
          exact_mod_cast h5
        have hret : (r.s₀ : ℝ) + logarithmic Br Qr M.data.b ≤ l := by
          refine le_trans (add_le_add le_rfl ?_) hmargin
          exact mul_le_mul ((le_max_left _ _).trans hBr) (pow_le_pow_right₀ hlog hQr)
            (pow_nonneg (zero_le_one.trans hlog) _) hBw.le
        obtain ⟨e⟩ := hRet S hS _ _ _ M.data (hb.symm ▸ hβr) hp hs hin S' hS' _ _ _ M'.data hb'
          hp' hs' hin' A A' l hA₀ m p hret (hrules hl₀) _ _ subset_rfl subset_rfl
          (fun x => match_nbhd_iff m (Nat.div_le_self l 4) x)
        exact ⟨e, fun _ => Iff.rfl⟩)
      r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' h1 h2 h3 h4
    rwa [hb] at key
  let := N.order
  let := N'.order
  obtain ⟨hin, hin'⟩ := hpair.incoming
  obtain ⟨hNN, hN'N', hNN'⟩ := hpair.matched
  have hZ' := stage R' hR' N' hpair.reference hin'
  refine ⟨stage R hR N hpair.actual hin, hZ', ?_,
    incr R R hR hR N N hpair.actual hpair.actual hin hin true hNN (fun _ => rfl),
    incr R' R' hR' hR' N' N' hpair.reference hpair.reference hin' hin' true hN'N' (fun _ => rfl),
    incr R R' hR hR' N N' hpair.actual hpair.reference hin hin' false hNN'
      (fun h => Bool.noConfusion h)⟩
  -- the symmetries of the reference torus
  have sym : ∀ σ : Site R' R' ≃ Site R' R', TorusSymmetry σ →
      ∀ q ∈ chart r.t.τ, endZ N' (q ∘ σ.symm) = endZ N' q := by
    intro σ hσ q _
    obtain ⟨S, hS, -, hfine⟩ := hpair.symmetric σ hσ
    obtain ⟨hp, hs⟩ := hpair.reference.rules
    obtain ⟨-, -, hchart, -⟩ := hpair.reference.step
    have h := ((HistorySymmetry.proof (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath hC hcD hcP R' hR'
      _ _ _ N'.data hp hs S hS).2 (spinState q) (by rw [hchart]; trivial)).1
    have he : S.act N'.data (spinState q) = spinState (q ∘ σ.symm) := by
      refine Prod.ext ?_ (funext fun e => e.elim)
      change q ∘ S.fine.symm = q ∘ σ.symm
      rw [hfine]
    rw [he] at h
    exact h
  refine ⟨fun a q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have h := sym (Equiv.addRight (-a)) (Or.inl ⟨-a, fun _ => rfl⟩) q hq
    have he : q ∘ (Equiv.addRight (-a)).symm = fun x => q (x + a) := by
      funext x
      simp
    rwa [he] at h
  · exact sym ((Equiv.neg (ZMod R')).prodCongr (Equiv.refl (ZMod R')))
      (Or.inr (Or.inl fun _ => rfl)) q hq
  · exact sym (Equiv.prodComm (ZMod R') (ZMod R')) (Or.inr (Or.inr fun _ => rfl)) q hq

end SigmaModel
