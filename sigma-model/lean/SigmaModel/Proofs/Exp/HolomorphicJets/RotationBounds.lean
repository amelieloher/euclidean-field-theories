module

public import SigmaModel.Proofs.Exp.LogSmooth.Grouping
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Ordinary jets on a finite read set (L1729, L6982, L7030)

The rotation jet bound controls the ordinary jets along any fixed rotation
path, with a constant depending only on the read set and the path.
-/

public section

namespace SigmaModel.HolomorphicJets

open Filter Set Metric Bg ObsJets
open scoped Topology
open LiftFlatScore (JetAt)

private theorem finite_path_jet {I : Type*} [Fintype I] {n r : ℕ} {J : Type*}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (path : E → Config I n) (good : Config I n → Prop) (w : ℝ)
    (hw : 0 < w ∧ w ≤ 1) {f : J → Config I n → ℂ} {b : J → ℝ}
    (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i p, good p → ∀ k (A : Fin k → I → Skew n),
      ContDiffAt ℝ r (fun z => f i (rotateSpins A z p)) 0)
    (hj : ∀ i p, good p → ∀ k ≤ r, ∀ A : Fin k → I → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => f i (rotateSpins A z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x D, good (path x) →
      JetAt r (fun y => fun j => (path y j : Amb n)) x D →
      JetAt r (fun y => f i (path y)) x
        (C * (max 1 (‖w⁻¹‖ * (D + D))) ^ r * b i) := by
  classical
  obtain ⟨C, hC, hchart⟩ := LogSmooth.chart_bound (I := I) (n := n) (𝕜 := ℂ) r
  refine ⟨r.factorial * C, by positivity, fun i x D hx hp => ?_⟩
  let p := path x
  let ext : (I → Amb n) → ℂ := fun v => f i fun j =>
    if h : v j ∈ sphere (0 : Amb n) 1 then ⟨v j,h⟩ else p j
  have hext (q : Config I n) : ext (fun j => (q j : Amb n)) = f i q := by
    unfold ext
    apply congrArg (f i)
    funext j
    simp
  have he (k : ℕ) (A : Fin k → I → Skew n) :
      (fun y => ext (fun j => (rotateSpins A y p j : Amb n))) =
        fun y => f i (rotateSpins A y p) := funext fun y => hext _
  obtain ⟨hsm, hbd⟩ := hchart (fun _ => w) p ext (b i) (fun _ => hw) (hb i)
    (fun k A => he k A ▸ hs i p hx k A)
    (fun k hk A hA => he k A ▸ hj i p hx k hk A hA)
  let a := fun y => fun j => (path y j : Amb n)
  let v := fun y => w⁻¹ • (a y - a x)
  have hv0 : v x = 0 := by simp [v]
  have ha : JetAt r a x D := hp
  have hv : JetAt r v x (‖w⁻¹‖ * (D + D)) := by
    refine (ha.sub ((JetAt.const r (a x) x).mono ?_)).smul _
    simpa only [norm_iteratedFDeriv_zero] using ha.norm_le 0 (Nat.zero_le r)
  have houter : JetAt r (ext ∘ moveSpins (fun _ => w) p) (v x) (C * b i) := by
    rw [hv0]
    exact ⟨hsm,hbd⟩
  have hfun : (ext ∘ moveSpins (fun _ => w) p) ∘ v = fun y => f i (path y) := by
    funext y
    change ext (moveSpins (fun _ => w) p (v y)) = _
    rw [← hext (path y)]
    congr 1
    funext j
    simp [moveSpins, v, a, p, smul_smul, mul_inv_cancel₀ hw.1.ne', normalizeVector]
  have h := hv.comp houter
  rw [hfun] at h
  exact h.mono (by ring_nf; exact le_rfl)

theorem local_rotation_pullback {G : Type} [AddCommGroup G] {n r m : ℕ} {J : Type*}
    {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : J → Config G n → ℂ} {b : J → ℝ}
    (hu : 0 < u) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, DependsOn (f i) (T.sites E : Set G))
    (hs : ∀ i p, (∀ e ∈ E, ‖T.diff p e‖ < 4 * u) →
      ∀ k (A : Fin k → G → Skew n), ContDiffAt ℝ r (fun z => f i (rotateSpins A z p)) 0)
    (hj : ∀ i, T.JetLe r u o E (f i) (b i))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (A : Fin m → G → Skew n) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ i x, x ∈ ball (0 : Fin m → ℝ) R →
      JetAt r (fun y => f i (rotateSpins A y q)) x (C * b i) := by
  classical
  let I := {x // x ∈ T.sites E}
  let extend (p : Config I n) : Config G n := fun x =>
    if hx : x ∈ T.sites E then p ⟨x,hx⟩ else q x
  let restr (p : Config G n) : Config I n := fun x => p x
  let good (p : Config I n) : Prop := ∀ e ∈ E, ‖T.diff (extend p) e‖ < 4 * u
  let f' (i : J) (p : Config I n) := f i (extend p)
  let path (y : Fin m → ℝ) := restr (rotateSpins A y q)
  let w := min u 1
  have hw : 0 < w ∧ w ≤ 1 := ⟨lt_min hu zero_lt_one, min_le_right _ _⟩
  have hre (p : Config G n) : ∀ x ∈ T.sites E, extend (restr p) x = p x := by
    intro x hx
    simp [extend, restr, hx]
  have hgood : ∀ᶠ y in 𝓝 (0 : Fin m → ℝ), good (path y) := by
    filter_upwards [LogSmooth.rotate_good hu q hq m A] with y hy e he
    rw [LogSmooth.chord_local E (hre _) e he]
    exact hy e he
  obtain ⟨R, hR, hRgood⟩ := Metric.mem_nhds_iff.mp hgood
  have hpath (p : Config I n) (k : ℕ) (B : Fin k → I → Skew n) :
      ∃ B' : Fin k → G → Skew n,
        (∀ j x, (∃ hx : x ∈ T.sites E, B' j x = B j ⟨x,hx⟩) ∨ B' j x = 0) ∧
        (∀ i, (fun z => f' i (rotateSpins B z p)) =
          fun z => f i (rotateSpins B' z (extend p))) := by
    let B' : Fin k → G → Skew n := fun j x =>
      if hx : x ∈ T.sites E then B j ⟨x,hx⟩ else 0
    refine ⟨B', fun j x => ?_, fun i => ?_⟩
    · by_cases hx : x ∈ T.sites E
      · exact Or.inl ⟨hx, by simp [B', hx]⟩
      · exact Or.inr (by simp [B', hx])
    · funext z
      apply hl i
      intro x hx
      change x ∈ T.sites E at hx
      simp [extend, B', rotateSpins, hx]
  have hsm (i : J) (p : Config I n) (hp : good p) (k : ℕ) (B : Fin k → I → Skew n) :
      ContDiffAt ℝ r (fun z => f' i (rotateSpins B z p)) 0 := by
    obtain ⟨B', _, he⟩ := hpath p k B
    rw [he i]
    exact hs i (extend p) hp k B'
  have hbd (i : J) (p : Config I n) (hp : good p) (k : ℕ) (hk : k ≤ r)
      (B : Fin k → I → Skew n)
      (hB : ∀ j x v, ‖Matrix.toEuclideanLin (B j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
      ‖iteratedFDeriv ℝ k (fun z => f' i (rotateSpins B z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i := by
    obtain ⟨B', hB', he⟩ := hpath p k B
    rw [he i]
    apply ExpLogTuples.mixed_le (hj i) hu (extend p) hp k hk B'
    intro j x v
    have hwu : w ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 :=
      (min_le_left u 1).trans (le_mul_of_one_le_right hu.le
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x o)])))
    rcases hB' j x with ⟨hx, he⟩ | he
    · rw [he]
      exact (hB j ⟨x,hx⟩ v).trans (mul_le_mul_of_nonneg_right hwu (norm_nonneg _))
    · rw [he]
      simp
      positivity
  obtain ⟨C, hC, hjet⟩ := finite_path_jet path good w hw hb hsm hbd
  let a := fun y => fun j : I => (path y j : Amb n)
  have ha : ContDiff ℝ r a := by
    apply contDiff_pi.mpr
    intro i
    have he : (fun y => a y i) =
        rotated 1 (q i) (parameterGenerator (fun j => A j i) 1) := by
      funext y
      change (rotateSpins A y q i : Amb n) = _
      rw [rotateSpins_ambient, rotated, parameterGenerator_apply]
      simp
    rw [he]
    exact rotated_smooth _ _ _
  obtain ⟨D, _, hD⟩ := JetAt.compact (isCompact_closedBall (0 : Fin m → ℝ) R)
    (fun x _ => ha.contDiffAt)
  refine ⟨R, C * (max 1 (‖w⁻¹‖ * (D + D))) ^ r, hR, by positivity, ?_⟩
  intro i x hx
  have h := hjet i x D (hRgood hx) (hD x (ball_subset_closedBall hx))
  have he : (fun y => f' i (path y)) = fun y => f i (rotateSpins A y q) :=
    funext fun y => hl i (hre _)
  rwa [he] at h

end SigmaModel.HolomorphicJets
