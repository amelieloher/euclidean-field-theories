module

public import SigmaModel.Statements.Join.Lattice
public import SigmaModel.Statements.Join.LocalPaths
public import SigmaModel.Statements.Join.PathCalculus

/-!
# l.del.join/lattice, L4 (P2:L4088–4089, L4158–4160, L4370–4372)
Assembly of the uniform joining result from the ring/release alternative and
constant-boundary contraction. The induction pays for a crude interior join
by finitely many releases, or finishes early at a constant ring.
-/

@[expose] public section

namespace SigmaModel

open Compact

private theorem fits_mono {p r s : ℕ} (h : r ≤ s) (hs : JoinFits p s) :
    JoinFits p r := by
  rcases hs with h0 | hs
  · exact Or.inl h0
  · exact Or.inr (by omega)

private theorem endpoint_energy {p : ℕ} {Q P : Finset (Site p p)}
    {q v : Config (Site p p) 3} {l h : ℝ} (hp : JoinPath Q P q v l h) :
    energyOn 1 Q v ≤ h := by
  obtain ⟨hl, f, _, hf, _, _, hE⟩ := hp
  simpa only [hf] using hE l ⟨hl, le_rfl⟩

private theorem endpoint_support {p : ℕ} {Q P : Finset (Site p p)}
    {q v : Config (Site p p) 3} {l h : ℝ} (hp : JoinPath Q P q v l h) :
    ∀ x ∉ P, v x = q x := by
  obtain ⟨hl, f, _, hf, hs, _, _⟩ := hp
  simpa only [hf] using hs l ⟨hl, le_rfl⟩

private theorem widen (hc : JoinPathCalculus.Stmt) {p : ℕ}
    {Q P P' : Finset (Site p p)} {q v : Config (Site p p) 3}
    {l m h h' : ℝ} (hp : JoinPath Q P q v l h) (hl : l ≤ m) (hh : h ≤ h')
    (hs : P ⊆ P') : JoinPath Q P' q v m h' :=
  (hc p Q P q v v l m h h').2.2 hp hl hh P' hs

private theorem reverse_path (hc : JoinPathCalculus.Stmt) {p : ℕ}
    {Q P : Finset (Site p p)} {q v : Config (Site p p) 3} {l h : ℝ}
    (hp : JoinPath Q P q v l h) : JoinPath Q P v q l h :=
  (hc p Q P q v v l l h h).1 hp

private theorem concat_path (hc : JoinPathCalculus.Stmt) {p : ℕ}
    {Q P : Finset (Site p p)} {q v w : Config (Site p p) 3} {l m h : ℝ}
    (hp : JoinPath Q P q v l h) (hp' : JoinPath Q P v w m h) :
    JoinPath Q P q w (l + m) h :=
  (hc p Q P q v w l m h h).2.1 hp hp'

private theorem budget_join (hc : JoinPathCalculus.Stmt) (hg : JoinBoxGeometry.Stmt)
    (hcrude : JoinCrudePath.Stmt) (htransfer : JoinAnnulusTransfer.Stmt)
    (hring : JoinRingOrRelease.Stmt) (hcontract : JoinConstantBoundary.Stmt)
    (l₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (c : Sph 3) :
    ∀ m a : ℕ, 2 ≤ a → l₀ < a →
      ∃ (R : ℕ) (length : ℝ), a ≤ R ∧ 0 ≤ length ∧
        ∀ p : ℕ, JoinFits p R → ∀ o : Site p p,
          ∀ Q : Finset (Site p p), ball o R ⊆ Q →
          ∀ q q' : Config (Site p p) 3, (∀ x ∉ ball o l₀, q x = q' x) →
          JoinPath Q (ball o R) q q' length
            (max (energyOn 1 Q q) (energyOn 1 Q q') +
              max (2 * δ) (8 * (2 * (l₀ : ℝ) + 1) ^ 2 - m * (δ / 4))) := by
  intro m
  induction m with
  | zero =>
    intro a _ ha
    refine ⟨a, Real.pi, le_rfl, Real.pi_pos.le, ?_⟩
    intro p hp o Q hQ q q' hqq
    have hsub := hg p o l₀ a ha.le
    have h := hcrude l₀ p (fits_mono ha.le hp) o Q (hsub.trans hQ) q q' hqq
    apply widen hc h le_rfl _ hsub
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact add_le_add_right (le_max_right _ _) _
  | succ m ih =>
    intro a ha hla
    obtain ⟨b, s, hab, hs, hstep⟩ := hring a δ ha hδ hδ1
    obtain ⟨k, hk, hinside⟩ := hcontract b δ hδ
    obtain ⟨R, L, hR, hL, hnext⟩ := ih (b + 1) (by omega) (by omega)
    have hbR : b ≤ R := by omega
    refine ⟨R, 2 * s + 2 * k + L, by omega, by positivity, ?_⟩
    intro p hp o Q hQ q q' hqq
    have hfit := fits_mono hbR hp
    have hbQ := (hg p o b R hbR).trans hQ
    obtain ⟨v, hv, hcase⟩ := hstep p hfit o Q hbQ q c (δ / 4) (by positivity) le_rfl
    obtain ⟨v', hv', hext, hinc⟩ :=
      htransfer l₀ a b p hla hab hfit o Q hbQ q q' v s δ hqq hv
    let H := max (energyOn 1 Q q) (energyOn 1 Q q') +
      max (2 * δ) (8 * (2 * (l₀ : ℝ) + 1) ^ 2 - (m + 1 : ℕ) * (δ / 4))
    have hmargin : max (energyOn 1 Q q) (energyOn 1 Q q') + 2 * δ ≤ H :=
      add_le_add_right (le_max_left _ _) _
    have hsub : joinAnnulus o a b ⊆ ball o R :=
      (Finset.sdiff_subset : joinAnnulus o a b ⊆ ball o (b - 1)).trans
        (hg p o (b - 1) R (by omega))
    have hvR := widen hc hv le_rfl
      (show energyOn 1 Q q + δ ≤ H by
        linarith [le_max_left (energyOn 1 Q q) (energyOn 1 Q q')]) hsub
    have hv'R := widen hc hv' le_rfl
      (show energyOn 1 Q q' + δ ≤ H by
        linarith [le_max_right (energyOn 1 Q q) (energyOn 1 Q q')]) hsub
    rcases hcase with hrelease | ⟨r, har, hrb, hconst⟩
    · have hrelease' : energyOn 1 Q v' ≤ energyOn 1 Q q' - δ / 4 := by linarith
      have hmid := hnext p hp o Q hQ v v' hext
      have hmax : max (energyOn 1 Q v) (energyOn 1 Q v') ≤
          max (energyOn 1 Q q) (energyOn 1 Q q') - δ / 4 := by
        apply max_le
        · linarith [le_max_left (energyOn 1 Q q) (energyOn 1 Q q')]
        · linarith [le_max_right (energyOn 1 Q q) (energyOn 1 Q q')]
      have hcap : max (energyOn 1 Q v) (energyOn 1 Q v') +
          max (2 * δ) (8 * (2 * (l₀ : ℝ) + 1) ^ 2 - m * (δ / 4)) ≤ H := by
        rw [add_max]
        apply max_le
        · linarith
        · dsimp [H]
          push_cast
          linarith [le_max_right (2 * δ)
            (8 * (2 * (l₀ : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) * (δ / 4))]
      have hmidR := widen hc hmid le_rfl hcap (by rfl)
      have hall := concat_path hc (concat_path hc hvR hmidR) (reverse_path hc hv'R)
      exact widen hc hall (by linarith) le_rfl (by rfl)
    · have hlr : l₀ ≤ r - 1 := by omega
      have hconst' : ∀ x ∈ joinRing o r, v' x = c := by
        intro x hx
        have hx' : x ∉ ball o l₀ := by
          intro h
          exact (Finset.mem_sdiff.mp hx).2 (hg p o l₀ (r - 1) hlr h)
        rw [← hext x hx']
        exact hconst x hx
      obtain ⟨w, hw, hflat⟩ := hinside r (by omega) hrb.le p hfit o Q hbQ v c hconst
      obtain ⟨w', hw', hflat'⟩ :=
        hinside r (by omega) hrb.le p hfit o Q hbQ v' c hconst'
      have hsame : w = w' := by
        funext x
        by_cases hx : x ∈ ball o r
        · rw [hflat x hx, hflat' x hx]
        · have hx₁ : x ∉ ball o (r - 1) :=
            fun h => hx (hg p o (r - 1) r (by omega) h)
          have hx₂ : x ∉ ball o l₀ := fun h => hx (hg p o l₀ r (by omega) h)
          rw [endpoint_support hw x hx₁, endpoint_support hw' x hx₁, hext x hx₂]
      have hsub' := hg p o (r - 1) R (by omega)
      have hwR := widen hc hw le_rfl
        (show energyOn 1 Q v + δ ≤ H by
          linarith [endpoint_energy hv, le_max_left (energyOn 1 Q q) (energyOn 1 Q q')])
        hsub'
      have hw'R := widen hc hw' le_rfl
        (show energyOn 1 Q v' + δ ≤ H by
          linarith [endpoint_energy hv', le_max_right (energyOn 1 Q q) (energyOn 1 Q q')])
        hsub'
      rw [← hsame] at hw'R
      have hall := concat_path hc (concat_path hc hvR hwR)
        (reverse_path hc (concat_path hc hv'R hw'R))
      exact widen hc hall (by linarith) le_rfl (by rfl)

/-- Checked assembly of L4 from the named local statements. -/
theorem joinLattice_of_localPaths (hc : JoinPathCalculus.Stmt) (hg : JoinBoxGeometry.Stmt)
    (hcrude : JoinCrudePath.Stmt) (ht : JoinAnnulusTransfer.Stmt)
    (hr : JoinRingOrRelease.Stmt) (hi : JoinConstantBoundary.Stmt) : JoinLattice.Stmt := by
  intro l₀ α hα
  let δ := min (α / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδα : 2 * δ ≤ α := by linarith [min_le_left (α / 2) (1 : ℝ)]
  let e : Sph 3 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  let F : ℝ := 8 * (2 * (l₀ : ℝ) + 1) ^ 2
  obtain ⟨m, hm⟩ := exists_nat_ge (F / (δ / 4))
  have hm' : F ≤ (m : ℝ) * (δ / 4) := (div_le_iff₀ (by positivity)).mp hm
  obtain ⟨R, L, hR, hL, h⟩ :=
    budget_join hc hg hcrude ht hr hi l₀ δ hδ hδ1 e m (l₀ + 2) (by omega) (by omega)
  refine ⟨R, L, by omega, hL, ?_⟩
  intro p hp o Q hQ q q' hqq
  apply widen hc (h p hp o Q hQ q q' hqq) le_rfl _ (by rfl)
  apply add_le_add_right
  exact max_le hδα (by dsimp [F] at hm'; linarith)

end SigmaModel
