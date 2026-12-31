module

public import SigmaModel.Proofs.FieldLocal.Local.CutoffMap
public import SigmaModel.Proofs.FieldLocal.Local.SchwartzMultiplication
public import SigmaModel.Proofs.FieldLocal.Local.Pairings

/-!
# `FieldLocalIdentification` (L522, L8311–L8313)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

/-- Two coordinates which are late for `g` agree on `g`. -/
private theorem late_agree {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)} (u : LocalFieldPath n ε T χ)
    (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)) (i j : ℕ)
    (hi : Set.EqOn (χ i) (fun _ => 1) (tsupport g))
    (hj : Set.EqOn (χ j) (fun _ => 1) (tsupport g)) :
    (u.val i t).toDistr g = (u.val j t).toDistr g := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [u.property.1 i j h t g, mul_eq_self _ _ hi]
  · rfl
  · rw [u.property.1 j i h t g, mul_eq_self _ _ hj]

private theorem coord_eq {n : ℕ} {ε T : ℝ} {χ : ℕ → 𝓢(E2, ℂ)} (u : LocalFieldPath n ε T χ)
    (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)) (i j : ℕ)
    (hj : Set.EqOn (χ j) (fun _ => 1) (tsupport (χ i))) :
    (u.val i t).toDistr g = (u.val j t).toDistr (SchwartzMap.smulLeftCLM ℂ (χ i) g) := by
  rw [u.property.1 i (i + j + 1) (by omega) t g]
  rcases lt_trichotomy j (i + j + 1) with h | h | h
  · rw [u.property.1 j _ h t, mul_mul_eq _ _ _ hj]
  · rw [← h]
  · omega

private theorem pairMap (n : ℕ) (ε T : ℝ) (hε : 0 < ε) (χ : ℕ → 𝓢(E2, ℂ))
    (hχ : IsFieldCutoffExhaustion χ) (ψ : 𝓢(E2, ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ F : C(LocalFieldPath n ε T χ, PathSpace n ε T),
        ∀ u j, Set.EqOn (χ j) (fun _ => 1) (tsupport ψ) →
          ∀ t g, (F u t).toDistr g =
            (u.val j t).toDistr (SchwartzMap.smulLeftCLM ℂ ψ g) := by
  obtain ⟨k, hk⟩ := (hχ.exhausts _ hψ).exists
  obtain ⟨M, hM⟩ := pathMap n ε T hε ψ hψ
  refine ⟨M.comp ⟨fun u => u.val k, (continuous_apply k).comp continuous_subtype_val⟩, ?_⟩
  intro u j hj t g
  change (M (u.val k) t).toDistr g = _
  rw [hM]
  exact late_agree u t _ k j (hk.mono (smul_support ψ g)) (hj.mono (smul_support ψ g))

private theorem changeMap (n : ℕ) (ε T : ℝ) (hε : 0 < ε) (χ ψ : ℕ → 𝓢(E2, ℂ))
    (hχ : IsFieldCutoffExhaustion χ) (hψ : IsFieldCutoffExhaustion ψ) :
    ∃ F : C(LocalFieldPath n ε T χ, LocalFieldPath n ε T ψ),
        ∀ u i j, Set.EqOn (χ j) (fun _ => 1) (tsupport (ψ i)) →
          ∀ t g, ((F u).val i t).toDistr g =
            (u.val j t).toDistr (SchwartzMap.smulLeftCLM ℂ (ψ i) g) := by
  choose F hF using fun i => pairMap n ε T hε χ hχ (ψ i) (hψ.compactSupport i)
  have hmem (u : LocalFieldPath n ε T χ) :
      (∀ i j : ℕ, i < j → ∀ (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)),
        (F i u t).toDistr g = (F j u t).toDistr (SchwartzMap.smulLeftCLM ℂ (ψ i) g)) ∧
      ∀ j (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)), (∀ x, (g x).im = 0) →
        ∀ c, ((F j u t).toDistr g c).im = 0 := by
    constructor
    · intro i j hij t g
      obtain ⟨k, hk1, hk2⟩ := ((hχ.exhausts _ (hψ.compactSupport i)).and
        (hχ.exhausts _ (hψ.compactSupport j))).exists
      rw [hF i u k hk1, hF j u k hk2, mul_mul_eq _ _ _ (hψ.oneOnSupport i j hij)]
    · intro j t g hg c
      obtain ⟨k, hk⟩ := (hχ.exhausts _ (hψ.compactSupport j)).exists
      rw [hF j u k hk]
      refine u.property.2 k t _ (fun x => ?_) c
      rw [smul_apply, Complex.mul_im, hg x, hψ.isReal j x]; ring
  exact ⟨⟨fun u => ⟨fun i => F i u, hmem u⟩,
    (continuous_pi fun i => (F i).continuous).subtype_mk _⟩, fun u i j h => hF i u j h⟩

private theorem change_change {n : ℕ} {ε T : ℝ} {χ ψ : ℕ → 𝓢(E2, ℂ)}
    (hχ : IsFieldCutoffExhaustion χ) (hψ : IsFieldCutoffExhaustion ψ)
    (F : LocalFieldPath n ε T χ → LocalFieldPath n ε T ψ)
    (G : LocalFieldPath n ε T ψ → LocalFieldPath n ε T χ)
    (hF : ∀ u i j, Set.EqOn (χ j) (fun _ => 1) (tsupport (ψ i)) →
          ∀ t g, ((F u).val i t).toDistr g =
            (u.val j t).toDistr (SchwartzMap.smulLeftCLM ℂ (ψ i) g))
    (hG : ∀ u i j, Set.EqOn (ψ j) (fun _ => 1) (tsupport (χ i)) →
          ∀ t g, ((G u).val i t).toDistr g =
            (u.val j t).toDistr (SchwartzMap.smulLeftCLM ℂ (χ i) g)) (u) : G (F u) = u := by
  apply Subtype.ext
  funext i
  apply path_ext
  intro t g
  obtain ⟨j, hj⟩ := (hψ.exhausts _ (hχ.compactSupport i)).exists
  obtain ⟨k, hk1, hk2⟩ := ((hχ.exhausts _ (hψ.compactSupport j)).and
    (hχ.exhausts _ (hχ.compactSupport i))).exists
  rw [hG _ i j hj, hF u j k hk1, mul_mul_eq _ _ _ hj, ← coord_eq u t g i k hk2]

/-- The converse half of the identification: every real path of distributions all of whose
cutoffs are paths in `H^{-ε}` is an element of the local path space. -/
private theorem surjective (n : ℕ) (ε T : ℝ) (χ : ℕ → 𝓢(E2, ℂ)) (hχ : IsFieldCutoffExhaustion χ)
    (D : Set.Icc (0 : ℝ) T → {g : 𝓢(E2, ℂ) // HasCompactSupport g} → EuclideanSpace ℂ (Fin n))
    (hD : ∀ ψ : 𝓢(E2, ℂ), HasCompactSupport ψ → ∃ F : PathSpace n ε T,
      ∀ t (g : 𝓢(E2, ℂ)) (hc : HasCompactSupport (SchwartzMap.smulLeftCLM ℂ ψ g)),
        (F t).toDistr g = D t ⟨SchwartzMap.smulLeftCLM ℂ ψ g, hc⟩)
    (hreal : ∀ t g, (∀ x, (g.val x).im = 0) → ∀ c, (D t g c).im = 0) :
    ∃! u : LocalFieldPath n ε T χ,
      ∀ i t (g : 𝓢(E2, ℂ)) (hc : HasCompactSupport (SchwartzMap.smulLeftCLM ℂ (χ i) g)),
        (u.val i t).toDistr g = D t ⟨SchwartzMap.smulLeftCLM ℂ (χ i) g, hc⟩ := by
  choose F hF using fun i => hD (χ i) (hχ.compactSupport i)
  have hc (i : ℕ) (g : 𝓢(E2, ℂ)) := smul_compact (hχ.compactSupport i) g
  refine ⟨⟨F, ?_, ?_⟩, fun i t g h => hF i t g h, ?_⟩
  · intro i j hij t g
    rw [hF i t g (hc i g), hF j t _ (hc j _)]
    congr 2
    exact (mul_mul_eq _ _ _ (hχ.oneOnSupport i j hij)).symm
  · intro j t g hg c
    rw [hF j t g (hc j g)]
    refine hreal t _ (fun x => ?_) c
    rw [smul_apply, Complex.mul_im, hg x, hχ.isReal j x]; ring
  · intro v hv
    apply Subtype.ext
    funext i
    exact path_ext fun t g => (hv i t g (hc i g)).trans (hF i t g (hc i g)).symm

end FieldLocalProof

open FieldLocalProof

theorem FieldLocalIdentification.proof : FieldLocalIdentification.Stmt := by
  intro n ε T hε hT χ hχ
  refine ⟨fun u => ?_, surjective n ε T χ hχ, fun ψ hψ => pairMap n ε T hε χ hχ ψ hψ,
    fun ψ hψ => ?_⟩
  · choose J hJ using fun g : {g : 𝓢(E2, ℂ) // HasCompactSupport g} =>
      (hχ.exhausts _ g.2).exists
    refine ⟨fun t g => (u.val (J g) t).toDistr g.val, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j t g hj
      exact late_agree u t g.val _ _ (hJ g) hj
    · intro g
      exact (continuous_pairing g.val).comp (u.val (J g)).continuous
    · intro i t g
      refine ⟨smul_compact (hχ.compactSupport i) g, ?_⟩
      rw [coord_eq u t g i (i + 1) (hχ.oneOnSupport i (i + 1) (by omega))]
      exact late_agree u t _ _ _ (hJ _)
        ((hχ.oneOnSupport i (i + 1) (by omega)).mono (smul_support _ _))
    · rintro D ⟨hD, -, -⟩
      funext t g
      exact hD (J g) t g (hJ g)
  · obtain ⟨F, hF⟩ := changeMap n ε T hε χ ψ hχ hψ
    obtain ⟨G, hG⟩ := changeMap n ε T hε ψ χ hψ hχ
    exact ⟨⟨⟨F, G, change_change hχ hψ F G hF hG, change_change hψ hχ G F hG hF⟩,
      F.continuous, G.continuous⟩, hF⟩

end SigmaModel
