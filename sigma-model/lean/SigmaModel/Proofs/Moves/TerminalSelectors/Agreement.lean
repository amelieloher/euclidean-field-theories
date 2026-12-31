module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Matching

/-!
# CompactTerminalSelectors: `EndpointMatches` and `EndpointSymmetric`

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536). The selectors of two matched
bond patches agree mark by mark, and the selectors of the reference torus commute with the
symmetries of the torus (P2:L1726-1738, L1769).
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.CapSmooth

namespace SigmaModel.CompactTerminalSelectors

open SigmaModel.MovesInitialSelectors

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-! ### Matches -/

section Matches

variable {P : Par} {d : Tests} {Dsw : ℕ} {e : Bond R} {e' : Bond R'}
  {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
  {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
  {Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ}
  {C CG c agr C' CG' c' agr' : ℝ} {k k' : ℕ} (S : Setup P d U Δ C CG c agr k)
  (S' : Setup P d U' Δ' C' CG' c' agr' k') (base : Sph n)

theorem bondSel_rulesAgree {s : ℕ} (m : Match (bondEnds e) (bondEnds e') s)
    (hs : 10 * P.patchRad d Dsw + 2 ≤ s) (hR : 8 * P.patchRad d Dsw + 4 < R) {same : Bool}
    (hm : m.sameGrid = same) (hagree : IncrementsAgree d.τ P.k P.r same Δ Δ')
    (Q : RulePatchMap (id : Site R R → Site R R) noObs (id : Site R' R' → Site R' R') noObs m) :
    Q.rulesAgree (bondSel P S.dim d Δ base Dsw e) (bondSel P S.dim d Δ' base Dsw e') true := by
  obtain ⟨Φ, hf, hg⟩ := exists_patchIso_match (M := P.patchRad d Dsw) m hs hR S.side
  have hms : P.patchRad d Dsw ≤ s := by omega
  have hiff : ∀ t ≤ P.patchRad d Dsw, ∀ x : neighbourhood (bondEnds e) s,
      x.val ∈ neighbourhood (bondEnds e) t ↔
        (m.equiv x).val ∈ neighbourhood (bondEnds e') t := by
    intro t ht x
    refine ⟨fun h => hf x ▸ Φ.mem ht h, fun h => ?_⟩
    have := Φ.mem' ht h
    rwa [hg x] at this
  let σ : Idx P Dsw e ≃ Idx P Dsw e' :=
    Equiv.sumCongr Φ.setEquiv (Φ.nbhdEquiv highRad_le_patchRad)
  refine MovesMixture.rulesAgree_mixture (nbhd_mono hms) (nbhd_mono hms)
    (hiff _ le_rfl) (hiff _ movingRad_le_patchRad)
    (fun _ => inferInstanceAs (BorelSpace (Sph n)))
    (fun _ => inferInstanceAs (BorelSpace (Sph n))) σ fun i => ?_
  have main : ∀ (high : Bool) (y : Site R R) (I : Finset (Site R R)),
      (∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) → I ⊆ switchSites Dsw e →
      MovesMixture.MarksAgree Q
        (flowRule S.dim P high y e.1 (neighbourhood (bondEnds e) (P.movingRad Dsw))
          (neighbourhood (bondEnds e) (P.patchRad d Dsw))
          (candWeight P S.dim d Δ base high y I))
        (flowRule S.dim P high (Φ.f y) e'.1 (neighbourhood (bondEnds e') (P.movingRad Dsw))
          (neighbourhood (bondEnds e') (P.patchRad d Dsw))
          (candWeight P S.dim d Δ' base high (Φ.f y) (I.image Φ.f))) true := by
    intro high y I hy hI
    refine ⟨Homeomorph.refl (Sph n), MeasurePreserving.id _, fun _ => rfl,
      fun r r' hr (z : Sph n) => ?_⟩
    have hr1 : ∀ x : neighbourhood (bondEnds e) s, r.1 x.val = r'.1 (m.equiv x).val := by
      intro x
      have h := hr.1 ⟨x.val, x.2⟩
      rwa [show (Q.fine ⟨x.val, x.2⟩).val = (m.equiv x).val from Q.fine_block ⟨x.val, x.2⟩] at h
    have hq : ∀ x ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw), r'.1 (Φ.f x) = r.1 x := by
      intro x hx
      have h := hf ⟨x, nbhd_mono hms hx⟩
      dsimp only at h
      rw [h]
      exact (hr1 ⟨x, nbhd_mono hms hx⟩).symm
    have hflow : ∀ t : ℝ, Q.agree (flowAt S.dim P high y t z r.1, r.2)
        (flowAt S.dim P high (Φ.f y) t z r'.1, r'.2) := by
      intro t
      refine ⟨fun x => ?_, fun w => w.1.elim⟩
      rw [show (Q.fine x).val = (m.equiv ⟨x.val, x.2⟩).val from Q.fine_block x]
      set xs : neighbourhood (bondEnds e) s := ⟨x.val, x.2⟩ with hxs
      change flowSphere S.dim (P.eta high y xs.val * t) z (r.1 xs.val) =
        flowSphere S.dim (P.eta high (Φ.f y) (m.equiv xs).val * t) z (r'.1 (m.equiv xs).val)
      rw [← hr1 xs]
      suffices h : P.eta high (Φ.f y) (m.equiv xs).val = P.eta high y xs.val by rw [h]
      by_cases hx : xs.val ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw)
      · rw [← hf xs]
        exact eta_iso Φ P high (near_mem hy) hx
      · have h1 : xs.val ∉ neighbourhood (bondEnds e) (P.movingRad Dsw) := fun h =>
          hx (nbhd_mono movingRad_le_patchRad h)
        have h2 : (m.equiv xs).val ∉ neighbourhood (bondEnds e') (P.movingRad Dsw) :=
          fun h => h1 ((hiff _ movingRad_le_patchRad xs).mpr h)
        have k1 : P.radius high ≤ siteMaxDist xs.val y :=
          not_lt.mp fun h => h1 (mem_moving_of S.radii hy _ h)
        have k2 : P.radius high ≤ siteMaxDist (m.equiv xs).val (Φ.f y) :=
          not_lt.mp fun h => h2 (mem_moving_of S.radii (near_image Φ hy) _ h)
        unfold Par.eta
        rw [P.etaFun_eq_zero S.radii high k1, P.etaFun_eq_zero S.radii high k2]
    refine ⟨?_, ?_, ?_, fun _ t _ _ => hflow _⟩
    · exact (candWeight_iso Φ S.dim base Δ Δ' S.radii high (S.closed_testSet high y) S.w_pos
        S.w_le_one hy (incrementsMatch_of_match S m Φ hf (by omega) hm hagree hy) hI hq z).symm
    · exact hflow _
    · change Q.agree ((flowPair S.dim P high y (P.time high) z).symm r)
        ((flowPair S.dim P high (Φ.f y) (P.time high) z).symm r')
      rw [flowPair_symm, flowPair_symm, flowPair_apply, flowPair_apply]
      exact hflow _
  rcases i with y | y
  · have h := main false y.1 (switchSites Dsw e) (idx_near (.inl y)) Finset.Subset.rfl
    rw [switchSites_image Φ] at h
    exact h
  · have h := main true y.1 ∅ (idx_near (.inr y)) (Finset.empty_subset _)
    rw [Finset.image_empty] at h
    exact h

end Matches

/-! ### Symmetries of the torus -/

section Symmetric

variable {P : Par} {d : Tests} {Dsw : ℕ} {U : Config (Site R R) n → ℝ}
  {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
  {C CG c agr : ℝ} {k : ℕ} (S : Setup P d U Δ C CG c agr k) (base : Sph n)

theorem torusSymmetry_ball {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ) (y : Site R R)
    (m : ℕ) : ball (σ y) m = (ball y m).map σ.toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, CompactPass.mem_ball_iff, CompactPass.mem_ball_iff]
  have h1 := MovesMixture.torusSymmetry_siteMaxDist h y (σ.symm x)
  rw [σ.apply_symm_apply] at h1
  rw [h1]

include S in
theorem incrementsMatch_of_symmetry {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ)
    {e e' : Bond R} (he : bondEnds e' = (bondEnds e).map σ.toEmbedding)
    (hinv : ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ →
      ∀ (A : Finset (Site R R)) (y : Site R R), A ⊆ ball y P.k →
      ∀ z ∈ IncrementPairs (n := n) d.τ A P.r,
        Δ (A.map σ.toEmbedding) (z.1 ∘ σ.symm) (z.2 ∘ σ.symm) = Δ A z.1 z.2)
    (y : Site R R) :
    IncrementsMatch (torusIso h he (P.patchRad d Dsw)) S.dim Δ Δ y := by
  intro high z q q' hq hch t ht
  change Δ (ball (σ y) P.k) q' (P.phi S.dim high (σ y) z t q') =
    Δ (ball y P.k) q (P.phi S.dim high y z t q)
  have hτ := abs_step S ht
  set q₂ : Config (Site R R) n := q ∘ σ.symm with hq₂
  have h2 : ∀ x ∈ P.readSet (σ y), q' x = q₂ x ∧ σ.symm x ∈ P.readSet y := by
    intro x hx
    have hx' : σ.symm x ∈ P.readSet y := by
      obtain ⟨w, hw, h1⟩ := MovesMixture.mem_nbhd.mp hx
      rw [torusSymmetry_ball h, Finset.mem_map_equiv] at hw
      refine MovesMixture.mem_nbhd.mpr ⟨σ.symm w, hw, ?_⟩
      have h3 := MovesMixture.torusSymmetry_siteDist h (σ.symm x) (σ.symm w)
      rw [σ.apply_symm_apply, σ.apply_symm_apply] at h3
      omega
    refine ⟨?_, hx'⟩
    have h3 : q' (σ (σ.symm x)) = q (σ.symm x) := hq _ hx'
    rwa [σ.apply_symm_apply] at h3
  have hch₂ : ∀ a ∈ P.readSet (σ y), ∀ c ∈ P.readSet (σ y), siteDist a c = 1 →
      ‖(q₂ a : Amb n) - q₂ c‖ ≤ d.τ / 24 := by
    intro a ha c hc hac
    have h3 := MovesMixture.torusSymmetry_siteDist h (σ.symm a) (σ.symm c)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h3
    exact hch _ (h2 a ha).2 _ (h2 c hc).2 (h3 ▸ hac)
  have hch' : ∀ a ∈ P.readSet (σ y), ∀ c ∈ P.readSet (σ y), siteDist a c = 1 →
      ‖(q' a : Amb n) - q' c‖ ≤ d.τ / 24 := by
    intro a ha c hc hac
    rw [(h2 a ha).1, (h2 c hc).1]
    exact hch₂ a ha c hc hac
  have hflow : P.phi S.dim high (σ y) z t q₂ = P.phi S.dim high y z t q ∘ σ.symm := by
    funext x
    have h3 : P.eta high (σ y) x = P.eta high y (σ.symm x) := by
      unfold Par.eta
      have h4 := MovesMixture.torusSymmetry_siteMaxDist h (σ.symm x) y
      rw [σ.apply_symm_apply] at h4
      rw [h4]
    change flowSphere S.dim (P.eta high (σ y) x * t) z (q (σ.symm x)) =
      flowSphere S.dim (P.eta high y (σ.symm x) * t) z (q (σ.symm x))
    rw [h3]
  have hA : ball y P.k ⊆ ball y P.k := Finset.Subset.rfl
  have hA' : ball (σ y) P.k ⊆ ball (σ y) P.k := Finset.Subset.rfl
  have p1 := incrementPairs_phi P S.radii S.side S.dim S.tau_pos high (σ y) z hτ hch'
  have p2 := incrementPairs_phi P S.radii S.side S.dim S.tau_pos high (σ y) z hτ hch₂
  have hloc := (S.inc (ball (σ y) P.k) (σ y) hA').1 _ p1 _ p2 fun x hx => by
    have hxr := core_subset_readSet P (σ y) hx
    refine ⟨(h2 x hxr).1, ?_⟩
    change flowSphere S.dim _ z (q' x) = flowSphere S.dim _ z (q₂ x)
    rw [(h2 x hxr).1]
  refine hloc.trans ?_
  rw [hflow, torusSymmetry_ball h]
  exact hinv σ h (ball y P.k) y hA _
    (incrementPairs_phi P S.radii S.side S.dim S.tau_pos high y z hτ hch)

theorem bondSel_symmetric {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ) {e e' : Bond R}
    (he : bondEnds e' = (bondEnds e).map σ.toEmbedding)
    (hinv : ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ →
      ∀ (A : Finset (Site R R)) (y : Site R R), A ⊆ ball y P.k →
      ∀ z ∈ IncrementPairs (n := n) d.τ A P.r,
        Δ (A.map σ.toEmbedding) (z.1 ∘ σ.symm) (z.2 ∘ σ.symm) = Δ A z.1 z.2) :
    (bondSel P S.dim d Δ base Dsw e').patch =
        (bondSel P S.dim d Δ base Dsw e).patch.map σ.toEmbedding ∧
      (bondSel P S.dim d Δ base Dsw e').moving =
        (bondSel P S.dim d Δ base Dsw e).moving.map σ.toEmbedding ∧
      MovesMixture.MarksConj
        (fun r : Config (Site R R) n × Config Empty n =>
          (r.1 ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm)) true
        (bondSel P S.dim d Δ base Dsw e) (bondSel P S.dim d Δ base Dsw e') := by
  set Φ := torusIso h he (P.patchRad d Dsw) with hΦ
  have hmap : ∀ t ≤ P.patchRad d Dsw,
      neighbourhood (bondEnds e') t = (neighbourhood (bondEnds e) t).map σ.toEmbedding := by
    intro t ht
    ext x
    rw [Finset.mem_map_equiv]
    refine ⟨fun hx => Φ.mem' ht hx, fun hx => ?_⟩
    have h1 : σ (σ.symm x) ∈ neighbourhood (bondEnds e') t := Φ.mem ht hx
    rwa [σ.apply_symm_apply] at h1
  refine ⟨hmap _ le_rfl, hmap _ movingRad_le_patchRad, ?_⟩
  let τ : Idx P Dsw e ≃ Idx P Dsw e' :=
    Equiv.sumCongr Φ.setEquiv (Φ.nbhdEquiv highRad_le_patchRad)
  refine MovesMixture.marksConj_mixture (fun _ => inferInstanceAs (BorelSpace (Sph n)))
    (fun _ => inferInstanceAs (BorelSpace (Sph n))) τ fun i => ?_
  have main : ∀ (high : Bool) (y : Site R R) (I : Finset (Site R R)),
      (∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) → I ⊆ switchSites Dsw e →
      MovesMixture.MarksConj
        (fun r : Config (Site R R) n × Config Empty n =>
          (r.1 ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm)) true
        (flowRule S.dim P high y e.1 (neighbourhood (bondEnds e) (P.movingRad Dsw))
          (neighbourhood (bondEnds e) (P.patchRad d Dsw))
          (candWeight P S.dim d Δ base high y I))
        (flowRule S.dim P high (σ y) e'.1 (neighbourhood (bondEnds e') (P.movingRad Dsw))
          (neighbourhood (bondEnds e') (P.patchRad d Dsw))
          (candWeight P S.dim d Δ base high (σ y) (I.image σ))) := by
    intro high y I hy hI
    refine ⟨Homeomorph.refl (Sph n), MeasurePreserving.id _, fun _ => rfl,
      fun r (z : Sph n) => ?_⟩
    have hq : ∀ x ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw),
        (r.1 ∘ σ.symm) (Φ.f x) = r.1 x := fun x _ => by
      change r.1 (σ.symm (σ x)) = r.1 x
      rw [σ.symm_apply_apply]
    have hflow : ∀ t : ℝ,
        (flowAt S.dim P high (σ y) t z (r.1 ∘ σ.symm), r.2 ∘ (Equiv.refl Empty).symm) =
          ((flowAt S.dim P high y t z r.1) ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm) := by
      intro t
      refine Prod.ext (funext fun x => ?_) rfl
      have h3 : P.eta high (σ y) x = P.eta high y (σ.symm x) := by
        unfold Par.eta
        have h4 := MovesMixture.torusSymmetry_siteMaxDist h (σ.symm x) y
        rw [σ.apply_symm_apply] at h4
        rw [h4]
      change flowSphere S.dim (P.eta high (σ y) x * t) z (r.1 (σ.symm x)) =
        flowSphere S.dim (P.eta high y (σ.symm x) * t) z (r.1 (σ.symm x))
      rw [h3]
    refine ⟨?_, hflow _, fun _ t _ _ => hflow _⟩
    exact candWeight_iso Φ S.dim base Δ Δ S.radii high (S.closed_testSet high y) S.w_pos
      S.w_le_one hy (incrementsMatch_of_symmetry S h he hinv y) hI hq z
  have himg : (switchSites Dsw e).image σ = switchSites Dsw e' := switchSites_image Φ
  rcases i with y | y
  · have k := main false y.1 (switchSites Dsw e) (idx_near (.inl y)) Finset.Subset.rfl
    rw [himg] at k
    exact k
  · have k := main true y.1 ∅ (idx_near (.inr y)) (Finset.empty_subset _)
    rw [Finset.image_empty] at k
    exact k

end Symmetric

end SigmaModel.CompactTerminalSelectors
