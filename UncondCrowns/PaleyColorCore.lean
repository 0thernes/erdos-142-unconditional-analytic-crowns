/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Pure-Kernel Literal-Tree Coloring Refutation Engine (`PaleyColorCore.lean`).
Eliminates call-by-name `isQRBool` re-evaluation and in-kernel greedy search via:
  1. Literal depth-10 `BoolTree` verified exact against `qrList p` in O(p) checks (`checkQRTreeExact`);
  2. One-sided Paley symmetry (`p ≡ 1 (mod 4)`) certified by explicit `√(-1) mod p` witness `neg1Root`;
  3. Zero-`List.erase` base-16 packed vertex-coloring refutation streams (`verifyColorRefute`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import UncondCrowns.ExactOpenExtremalsAndRecords

namespace UncondCrowns.ExactExtremals

def stepBT (half : Nat) (T : BoolTree) (r : Nat) (k : BoolTree → Nat → Bool) : Bool :=
  match T with
  | .leaf b => b
  | .node l r0 => if r < half then k l r else k r0 (r - half)

def qrGet10Fast (T : BoolTree) (r : Nat) : Bool :=
  stepBT 512 T r fun T r => stepBT 256 T r fun T r => stepBT 128 T r fun T r =>
  stepBT 64 T r fun T r => stepBT 32 T r fun T r => stepBT 16 T r fun T r =>
  stepBT 8 T r fun T r => stepBT 4 T r fun T r => stepBT 2 T r fun T r =>
  stepBT 1 T r fun T _ => match T with | .leaf b => b | .node _ _ => false

def qnrAdjSym10 (T : BoolTree) (a b : Nat) : Bool :=
  !qrGet10Fast T (if b ≤ a then a - b else b - a)

theorem qnrAdjSym10_symm (T : BoolTree) (a b : Nat) :
    qnrAdjSym10 T a b = qnrAdjSym10 T b a := by
  unfold qnrAdjSym10
  by_cases h : b ≤ a
  · by_cases h2 : a ≤ b
    · have : a = b := by omega
      subst this; simp
    · simp [h, h2]
  · have h2 : a ≤ b := by omega
    simp [h, h2]

def checkQRTreeExact (p : Nat) (T : BoolTree) : Bool :=
  isPrimeBool p && (p % 2 == 1) && (p ≤ 1024) &&
  !qrGet10Fast T 0 &&
  (List.range ((p - 1) / 2)).all (fun k => qrGet10Fast T (((k + 1) * (k + 1)) % p)) &&
  ((List.range p).filter (fun r => qrGet10Fast T r)).length == (p - 1) / 2

theorem qrGet10Fast_exact_iff {p : Nat} {T : BoolTree} (hchk : checkQRTreeExact p T = true) :
    IsPrimeNat p ∧ p % 2 = 1 ∧ p ≤ 1024 ∧
    ∀ r < p, qrGet10Fast T r = true ↔ IsQR p r := by
  unfold checkQRTreeExact at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
             List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hpB, hodd⟩, hp1024⟩, _⟩, hqr_all⟩, hlenT⟩
  have hp := isPrimeNat_of_bool hpB
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨hp, hodd, hp1024, fun r hr => ?_⟩
  let Q := qrList p
  let L := (List.range p).filter (fun x => qrGet10Fast T x)
  have hQ_nd : Q.Nodup := qrList_nodup hp hodd
  have hQ_len : Q.length = (p - 1) / 2 := by unfold Q qrList; simp
  have hL_nd : L.Nodup := List.nodup_range.filter _
  have hQ_sub_L : ∀ x ∈ Q, x ∈ L := by
    intro x hx; unfold Q qrList at hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hp_pos), hqr_all k (List.mem_range.mp hk)⟩
  have hL_iff_Q : ∀ x, x ∈ L ↔ x ∈ Q := by
    intro x; constructor
    · intro hxL
      by_cases hxQ : x ∈ Q
      · exact hxQ
      · exfalso
        have hsub : ∀ y ∈ Q, y ∈ L.erase x := fun y hy =>
          (List.mem_erase_of_ne (fun h => hxQ (by rw [← h]; exact hy))).mpr (hQ_sub_L y hy)
        have hle := nodup_length_le_of_subset hQ_nd hsub
        rw [hQ_len, List.length_erase_of_mem hxL, hlenT] at hle
        have hpos : 0 < (p - 1) / 2 := by have := hp.1; omega
        omega
    · exact hQ_sub_L x
  rw [← mem_qrList_iff hp hodd hr]
  constructor
  · intro ht; exact (hL_iff_Q r).mp (List.mem_filter.mpr ⟨List.mem_range.mpr hr, ht⟩)
  · intro hq; exact (List.mem_filter.mp ((hL_iff_Q r).mpr hq)).2

theorem isQR_absDiff_iff {p neg1Root a b : Nat}
    (hp : IsPrimeNat p) (hneg1 : (neg1Root * neg1Root) % p = p - 1)
    (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    IsQR p ((a + p - b) % p) ↔ IsQR p (if b ≤ a then a - b else b - a) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpm1_qr : IsQR p (p - 1) := by
    have hpm1_mod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨by rw [hpm1_mod]; have := hp.1; omega, neg1Root % p, Nat.mod_lt _ hp_pos, ?_⟩
    rw [hpm1_mod]
    calc (neg1Root % p * (neg1Root % p)) % p = (neg1Root * neg1Root) % p := by
           rw [Nat.mul_mod (neg1Root % p), Nat.mod_mod, ← Nat.mul_mod]
      _ = p - 1 := hneg1
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    have heq : (a + p - b) % p = a - b := by
      rw [show a + p - b = (a - b) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq]
  · simp only [hba, ↓reduceIte]
    have hd_lt : b - a < p := by omega
    have hneg_mod : ((p - 1) * (b - a)) % p = (a + p - b) % p := by
      have hid : (p - 1) * (b - a) + (b - a) = p * (b - a) := by
        calc (p - 1) * (b - a) + (b - a) = (p - 1) * (b - a) + 1 * (b - a) := by rw [Nat.one_mul]
          _ = (p - 1 + 1) * (b - a) := (Nat.add_mul ..).symm
          _ = p * (b - a) := by rw [Nat.sub_add_cancel (by omega)]
      have h1 : ((p - 1) * (b - a) + (b - a)) % p = 0 := by rw [hid, Nat.mul_mod_right]
      have h2 : ((a + p - b) + (b - a)) % p = 0 := by
        rw [show a + p - b + (b - a) = p by omega, Nat.mod_self]
      have h3 : (((p - 1) * (b - a)) % p + (b - a)) % p = ((a + p - b) % p + (b - a)) % p := by
        rw [Nat.add_mod (((p - 1) * (b - a)) % p), Nat.mod_mod, ← Nat.add_mod, h1,
            Nat.add_mod ((a + p - b) % p), Nat.mod_mod, ← Nat.add_mod, h2]
      exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) h3
    have hneg_mod2 : ((p - 1) * ((a + p - b) % p)) % p = (b - a) % p := by
      rw [← hneg_mod]
      have hpm1_sq : ((p - 1) * (p - 1)) % p = 1 := by
        have hid : (p - 1) * (p - 1) + 2 * (p - 1) + 1 = p * p := by
          have h1 : (p - 1) * p + p = p * p := by
            have := Nat.sub_add_cancel (show 1 ≤ p by omega)
            calc (p - 1) * p + p = (p - 1) * p + 1 * p := by rw [Nat.one_mul]
              _ = ((p - 1) + 1) * p := (Nat.add_mul ..).symm
              _ = p * p := by rw [this]
          have h2 : (p - 1) * (p - 1) + (p - 1) = (p - 1) * p := by
            calc (p - 1) * (p - 1) + (p - 1) = (p - 1) * (p - 1) + (p - 1) * 1 := by rw [Nat.mul_one]
              _ = (p - 1) * ((p - 1) + 1) := (Nat.mul_add ..).symm
              _ = (p - 1) * p := by rw [Nat.sub_add_cancel (by omega)]
          have : 2 * (p - 1) = (p - 1) + (p - 1) := Nat.two_mul (p - 1)
          omega
        have hsum : (p - 1) * (p - 1) = (p - 2) * p + 1 := by
          have : (p - 2) * p + 2 * p = p * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hp.1]
          have : 2 * (p - 1) + 2 = 2 * p := by omega
          omega
        rw [hsum, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hp.1; omega)]
      calc ((p - 1) * (((p - 1) * (b - a)) % p)) % p
          = ((p - 1) * ((p - 1) * (b - a))) % p := by
              rw [Nat.mul_mod (p - 1) (((p - 1) * (b - a)) % p), Nat.mod_mod, ← Nat.mul_mod]
        _ = (((p - 1) * (p - 1)) * (b - a)) % p := by rw [Nat.mul_assoc]
        _ = (((p - 1) * (p - 1)) % p * ((b - a) % p)) % p := Nat.mul_mod ..
        _ = (1 * ((b - a) % p)) % p := by rw [hpm1_sq]
        _ = (b - a) % p := by rw [Nat.one_mul, Nat.mod_mod]
    constructor
    · intro hqr
      have hprod := qr_mul_qr_is_qr hp hpm1_qr hqr
      rw [hneg_mod2] at hprod
      rwa [Nat.mod_eq_of_lt hd_lt] at hprod
    · intro hqr
      have hprod := qr_mul_qr_is_qr hp hpm1_qr hqr
      rwa [hneg_mod] at hprod

def addToColorBucket (adj : Nat → Nat → Bool) (v : Nat) : Nat → List (List Nat) → Option (List (List Nat))
  | _, [] => none
  | 0, b :: bs => if b.all (fun u => !adj v u) then some ((v :: b) :: bs) else none
  | c + 1, b :: bs =>
      match addToColorBucket adj v c bs with
      | none => none
      | some bs' => some (b :: bs')

def partitionColor (adj : Nat → Nat → Bool) (numColors : Nat) :
    List Nat → Nat → List (List Nat) → List Nat → List Nat → Option (List Nat × List Nat)
  | [], _, _, colored, unc => some (colored, unc)
  | v :: vs, code, buckets, colored, unc =>
      let c := code % 16
      let code' := code / 16
      if c < numColors then
        match addToColorBucket adj v c buckets with
        | none => none
        | some buckets' => partitionColor adj numColors vs code' buckets' (v :: colored) unc
      else partitionColor adj numColors vs code' buckets colored (v :: unc)

def verifyUnc (adj : Nat → Nat → Bool) (step : List Nat → List Nat → Option (List Nat))
    (colored : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], st => some st
  | u :: us, st =>
      match step ((colored ++ us).filter (fun w => adj u w)) st with
      | none => none
      | some st' => verifyUnc adj step colored us st'

def verifyColorRefute (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _, [], st => some st
  | k + 1, v :: vs, st =>
      match st with
      | [] => none
      | code :: rest =>
          match partitionColor adj k (v :: vs) code (List.replicate k []) [] [] with
          | none => none
          | some (colored, unc) => verifyUnc adj (verifyColorRefute adj k) colored unc rest

def BucketsIndep (adj : Nat → Nat → Bool) (buckets : List (List Nat)) : Prop :=
  ∀ B ∈ buckets, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = false

theorem addToColorBucket_sound {adj : Nat → Nat → Bool}
    (hsymm : ∀ a b, adj a b = adj b a) (v : Nat) :
    ∀ (c : Nat) (buckets buckets' : List (List Nat)),
      BucketsIndep adj buckets →
      addToColorBucket adj v c buckets = some buckets' →
      BucketsIndep adj buckets' ∧ buckets'.length = buckets.length ∧
      (∀ x, (∃ B ∈ buckets', x ∈ B) ↔ x = v ∨ (∃ B ∈ buckets, x ∈ B)) := by
  intro c; induction c with
  | zero =>
    intro buckets buckets' hind h
    cases buckets with
    | nil => cases h
    | cons b bs =>
      unfold addToColorBucket at h
      by_cases hall : b.all (fun u => !adj v u) = true
      · simp only [hall, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hno : ∀ u ∈ b, adj v u = false := by
          intro u hu; have := List.all_eq_true.mp hall u hu; simpa using this
        refine ⟨?_, rfl, ?_⟩
        · intro B hB x hx y hy hxy
          rcases List.mem_cons.mp hB with rfl | hBbs
          · rcases List.mem_cons.mp hx with rfl | hxb <;> rcases List.mem_cons.mp hy with rfl | hyb
            · exact absurd rfl hxy
            · exact hno y hyb
            · rw [hsymm]; exact hno x hxb
            · exact hind b (List.mem_cons_self ..) x hxb y hyb hxy
          · exact hind B (List.mem_cons_of_mem _ hBbs) x hx y hy hxy
        · intro x; constructor
          · rintro ⟨B, hB, hxB⟩
            rcases List.mem_cons.mp hB with rfl | hBbs
            · rcases List.mem_cons.mp hxB with rfl | hxb
              · exact Or.inl rfl
              · exact Or.inr ⟨b, List.mem_cons_self .., hxb⟩
            · exact Or.inr ⟨B, List.mem_cons_of_mem _ hBbs, hxB⟩
          · intro hx
            rcases hx with rfl | ⟨B, hB, hxB⟩
            · exact ⟨x :: b, List.mem_cons_self .., List.mem_cons_self ..⟩
            · rcases List.mem_cons.mp hB with rfl | hBbs
              · exact ⟨v :: B, List.mem_cons_self .., List.mem_cons_of_mem _ hxB⟩
              · exact ⟨B, List.mem_cons_of_mem _ hBbs, hxB⟩
      · have hallf : b.all (fun u => !adj v u) = false := by
          cases h' : b.all (fun u => !adj v u); rfl; exact absurd h' hall
        simp only [hallf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | succ c ih =>
    intro buckets buckets' hind h
    cases buckets with
    | nil => cases h
    | cons b bs =>
      unfold addToColorBucket at h
      cases hrec : addToColorBucket adj v c bs with
      | none => rw [hrec] at h; cases h
      | some bs' =>
        rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
        have hind_bs : BucketsIndep adj bs := fun B hB => hind B (List.mem_cons_of_mem _ hB)
        obtain ⟨hind', hlen', hmem'⟩ := ih bs bs' hind_bs hrec
        refine ⟨?_, by simp [hlen'], ?_⟩
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hBbs'
          · exact hind B (List.mem_cons_self ..)
          · exact hind' B hBbs'
        · intro x; constructor
          · rintro ⟨B, hB, hxB⟩
            rcases List.mem_cons.mp hB with rfl | hBbs'
            · exact Or.inr ⟨B, List.mem_cons_self .., hxB⟩
            · rcases (hmem' x).mp ⟨B, hBbs', hxB⟩ with rfl | ⟨B0, hB0, hx0⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨B0, List.mem_cons_of_mem _ hB0, hx0⟩
          · intro hx
            rcases hx with rfl | ⟨B, hB, hxB⟩
            · rcases (hmem' x).mpr (Or.inl rfl) with ⟨B0, hB0, hv0⟩
              exact ⟨B0, List.mem_cons_of_mem _ hB0, hv0⟩
            · rcases List.mem_cons.mp hB with rfl | hBbs
              · exact ⟨B, List.mem_cons_self .., hxB⟩
              · rcases (hmem' x).mpr (Or.inr ⟨B, hBbs, hxB⟩) with ⟨B0, hB0, hx0⟩
                exact ⟨B0, List.mem_cons_of_mem _ hB0, hx0⟩

theorem partitionColor_sound {adj : Nat → Nat → Bool}
    (hsymm : ∀ a b, adj a b = adj b a) (numColors : Nat) :
    ∀ (vs : List Nat) (code : Nat) (buckets : List (List Nat)) (colored unc colored' unc' : List Nat),
      BucketsIndep adj buckets →
      (∀ x ∈ colored, ∃ B ∈ buckets, x ∈ B) →
      partitionColor adj numColors vs code buckets colored unc = some (colored', unc') →
      ∃ buckets' : List (List Nat),
        BucketsIndep adj buckets' ∧ buckets'.length = buckets.length ∧
        (∀ x ∈ colored', ∃ B ∈ buckets', x ∈ B) ∧
        (∀ x, (x ∈ vs ∨ x ∈ colored ∨ x ∈ unc) → x ∈ colored' ∨ x ∈ unc') := by
  intro vs; induction vs with
  | nil =>
    intro code buckets colored unc colored' unc' hind hcol h
    unfold partitionColor at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨buckets, hind, rfl, hcol, fun x hx => by rcases hx with h1 | h2 | h3; cases h1; exact Or.inl h2; exact Or.inr h3⟩
  | cons v vs ih =>
    intro code buckets colored unc colored' unc' hind hcol h
    unfold partitionColor at h; dsimp only at h
    by_cases hc : code % 16 < numColors
    · simp only [hc, ↓reduceIte] at h
      cases hadd : addToColorBucket adj v (code % 16) buckets with
      | none => rw [hadd] at h; cases h
      | some buckets1 =>
        rw [hadd] at h
        obtain ⟨hind1, hlen1, hmem1⟩ := addToColorBucket_sound hsymm v (code % 16) buckets buckets1 hind hadd
        have hcol1 : ∀ x ∈ v :: colored, ∃ B ∈ buckets1, x ∈ B := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hxc
          · exact (hmem1 x).mpr (Or.inl rfl)
          · exact (hmem1 x).mpr (Or.inr (hcol x hxc))
        obtain ⟨buckets', hind', hlen', hcol', hcov'⟩ := ih (code / 16) buckets1 (v :: colored) unc colored' unc' hind1 hcol1 h
        refine ⟨buckets', hind', hlen'.trans hlen1, hcol', fun x hx => ?_⟩
        apply hcov' x
        rcases hx with hv | hxc | hxu
        · rcases List.mem_cons.mp hv with rfl | hvs
          · exact Or.inr (Or.inl (List.mem_cons_self ..))
          · exact Or.inl hvs
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hxc))
        · exact Or.inr (Or.inr hxu)
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨buckets', hind', hlen', hcol', hcov'⟩ := ih (code / 16) buckets colored (v :: unc) colored' unc' hind hcol h
      refine ⟨buckets', hind', hlen', hcol', fun x hx => ?_⟩
      apply hcov' x
      rcases hx with hv | hxc | hxu
      · rcases List.mem_cons.mp hv with rfl | hvs
        · exact Or.inr (Or.inr (List.mem_cons_self ..))
        · exact Or.inl hvs
      · exact Or.inr (Or.inl hxc)
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hxu))

theorem clique_hits_unc {adj : Nat → Nat → Bool} :
    ∀ (buckets : List (List Nat)) (Q unc : List Nat),
      BucketsIndep adj buckets →
      Q.Nodup →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → adj a b = true) →
      buckets.length < Q.length →
      (∀ q ∈ Q, (∃ B ∈ buckets, q ∈ B) ∨ q ∈ unc) →
      ∃ u ∈ unc, u ∈ Q := by
  intro buckets; induction buckets with
  | nil =>
    intro Q unc _ _ _ hlt hcov
    cases Q with
    | nil => simp at hlt
    | cons q _ =>
      rcases hcov q (List.mem_cons_self ..) with ⟨B, hB, _⟩ | hqu
      · cases hB
      · exact ⟨q, hqu, List.mem_cons_self ..⟩
  | cons B bs ih =>
    intro Q unc hind hnd hclq hlt hcov
    have hind_bs : BucketsIndep adj bs := fun B0 hB0 => hind B0 (List.mem_cons_of_mem _ hB0)
    cases hf : Q.find? (fun q => B.contains q) with
    | none =>
      have hnotB : ∀ q ∈ Q, q ∉ B := by
        intro q hq hqB
        have hfn := List.find?_eq_none.mp hf q hq
        have hc : B.contains q = true := by simpa [List.contains_eq_mem] using hqB
        exact hfn hc
      refine ih Q unc hind_bs hnd hclq (by simp at hlt; omega) (fun q hq => ?_)
      rcases hcov q hq with ⟨B0, hB0, hq0⟩ | hqu
      · rcases List.mem_cons.mp hB0 with rfl | hBbs
        · exact absurd hq0 (hnotB q hq)
        · exact Or.inl ⟨B0, hBbs, hq0⟩
      · exact Or.inr hqu
    | some q0 =>
      have hq0Q : q0 ∈ Q := List.mem_of_find?_eq_some hf
      have hq0B : q0 ∈ B := by simpa [List.contains_eq_mem] using (List.find?_some hf)
      have hother_notB : ∀ q ∈ Q.erase q0, q ∉ B := by
        intro q hq hqB
        have hne : q ≠ q0 := ne_of_mem_erase_nodup hnd hq
        have hqQ : q ∈ Q := List.mem_of_mem_erase hq
        have ht : adj q q0 = true := hclq q hqQ q0 hq0Q hne
        have hf' : adj q q0 = false := hind B (List.mem_cons_self ..) q hqB q0 hq0B hne
        rw [ht] at hf'; cases hf'
      have hlenE : bs.length < (Q.erase q0).length := by
        have hle := List.length_erase_of_mem hq0Q
        simp at hlt; omega
      obtain ⟨u, hu_unc, hu_er⟩ :=
        ih (Q.erase q0) unc hind_bs (hnd.erase q0)
          (fun a ha b hb hab => hclq a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab)
          hlenE (fun q hq => by
            rcases hcov q (List.mem_of_mem_erase hq) with ⟨B0, hB0, hq0⟩ | hqu
            · rcases List.mem_cons.mp hB0 with rfl | hBbs
              · exact absurd hq0 (hother_notB q hq)
              · exact Or.inl ⟨B0, hBbs, hq0⟩
            · exact Or.inr hqu)
      exact ⟨u, hu_unc, List.mem_of_mem_erase hu_er⟩

theorem verifyUnc_sound {adj : Nat → Nat → Bool} {step : List Nat → List Nat → Option (List Nat)} {k : Nat}
    (hstep : ∀ (L Q st st' : List Nat), Q.Nodup → (∀ q ∈ Q, q ∈ L) →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → adj a b = true) → k ≤ Q.length → step L st = some st' → False) :
    ∀ (colored unc Q st st' : List Nat),
      Q.Nodup →
      (∀ q ∈ Q, q ∈ colored ∨ q ∈ unc) →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → adj a b = true) →
      k + 1 ≤ Q.length →
      (∃ u ∈ unc, u ∈ Q) →
      verifyUnc adj step colored unc st = some st' → False := by
  intro colored unc; induction unc with
  | nil => intro _ _ _ _ _ _ _ ⟨_, h, _⟩ _; cases h
  | cons u us ih =>
    intro Q st st' hnd hcov hclq hk ⟨w, hw_unc, hwQ⟩ h
    unfold verifyUnc at h
    cases hrec : step ((colored ++ us).filter (fun x => adj u x)) st with
    | none => rw [hrec] at h; cases h
    | some st1 =>
      rw [hrec] at h
      by_cases huQ : u ∈ Q
      · refine hstep ((colored ++ us).filter (fun x => adj u x)) (Q.erase u) st st1 (hnd.erase u) ?_ ?_ ?_ hrec
        · intro q hq
          have hne : q ≠ u := ne_of_mem_erase_nodup hnd hq
          have hqQ : q ∈ Q := List.mem_of_mem_erase hq
          refine List.mem_filter.mpr ⟨List.mem_append.mpr ?_, hclq u huQ q hqQ hne.symm⟩
          rcases hcov q hqQ with hc | hu'
          · exact Or.inl hc
          · rcases List.mem_cons.mp hu' with rfl | hus
            · exact absurd rfl hne
            · exact Or.inr hus
        · intro a ha b hb hab
          exact hclq a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab
        · have := List.length_erase_of_mem huQ; omega
      · have hwus : w ∈ us := by
          rcases List.mem_cons.mp hw_unc with rfl | h'
          · exact absurd hwQ huQ
          · exact h'
        refine ih Q st1 st' hnd ?_ hclq hk ⟨w, hwus, hwQ⟩ h
        intro q hq
        rcases hcov q hq with hc | hu'
        · exact Or.inl hc
        · rcases List.mem_cons.mp hu' with rfl | hus
          · exact absurd hq huQ
          · exact Or.inr hus

theorem verifyColorRefute_sound {adj : Nat → Nat → Bool}
    (hsymm : ∀ a b, adj a b = adj b a) :
    ∀ (k : Nat) (V Q st st' : List Nat),
      Q.Nodup → (∀ q ∈ Q, q ∈ V) →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → adj a b = true) →
      k ≤ Q.length →
      verifyColorRefute adj k V st = some st' → False := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro V Q st st' hnd hsub hclq hk h
    cases V with
    | nil =>
      cases Q with
      | nil => simp at hk
      | cons q _ => exact absurd (hsub q (List.mem_cons_self ..)) (by simp)
    | cons v vs =>
      unfold verifyColorRefute at h
      cases st with
      | nil => cases h
      | cons code rest =>
        dsimp only at h
        cases hp : partitionColor adj k (v :: vs) code (List.replicate k []) [] [] with
        | none => rw [hp] at h; cases h
        | some cu =>
          rcases cu with ⟨colored, unc⟩
          rw [hp] at h
          have hind0 : BucketsIndep adj (List.replicate k []) := by
            intro B hB; have := List.eq_of_mem_replicate hB; subst this; intro _ h0; cases h0
          obtain ⟨buckets', hind', hlen', hcol', hcov'⟩ :=
            partitionColor_sound hsymm k (v :: vs) code (List.replicate k []) [] [] colored unc hind0
              (fun _ h0 => by cases h0) hp
          rw [List.length_replicate] at hlen'
          have hQ_cov : ∀ q ∈ Q, q ∈ colored ∨ q ∈ unc := fun q hq => hcov' q (Or.inl (hsub q hq))
          have hhit : ∃ u ∈ unc, u ∈ Q :=
            clique_hits_unc buckets' Q unc hind' hnd hclq (by omega)
              (fun q hq => match hQ_cov q hq with
                | Or.inl hc => Or.inl (hcol' q hc)
                | Or.inr hu => Or.inr hu)
          exact verifyUnc_sound ih colored unc Q rest st' hnd hQ_cov hclq hk hhit h

def commonSym (p g : Nat) (T : BoolTree) : List Nat :=
  (List.range p).filter (fun x =>
    x != 0 && x != g && !qrGet10Fast T x && !qrGet10Fast T (if g ≤ x then x - g else g - x))

def isSqFreeWitnessSym (p : Nat) (T : BoolTree) (W : List Nat) : Bool :=
  W.Nodup && W.all (fun a => a < p) &&
  W.all (fun a => W.all (fun b => if a == b then true else !qrGet10Fast T (if b ≤ a then a - b else b - a)))

def checkPaleyColorCert (p g m neg1Root : Nat) (T : BoolTree) (W stream : List Nat) : Bool :=
  checkQRTreeExact p T &&
  ((neg1Root * neg1Root) % p == p - 1) &&
  (g < p) && (1 ≤ m) && (g != 0) && !qrGet10Fast T g &&
  isSqFreeWitnessSym p T W && (W.length == m) &&
  (verifyColorRefute (qnrAdjSym10 T) (m - 1) (commonSym p g T) stream == some [])

/-- **Master Soundness Theorem for Literal-Tree Coloring Refutation Certificates (`PaleyColorCore`):**
    Certifies BOTH the exact witness `W` (`|W| = m`) AND the tight universal upper bound `|A| ≤ m`! -/
theorem exact_sarkozy_of_color_cert {p g m neg1Root : Nat} {T : BoolTree} {W stream : List Nat}
    (h : checkPaleyColorCert p g m neg1Root T W stream = true) :
    (IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m) := by
  unfold checkPaleyColorCert at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hT, hneg1⟩, hglt⟩, hm1⟩, hg0⟩, hg_nqrT⟩, hW⟩, hWlen⟩, href⟩
  obtain ⟨hp, hodd, hp1024, hTiff⟩ := qrGet10Fast_exact_iff hT
  have hp_pos : 0 < p := by have := hp.1; omega
  have hg_qnr : IsQNR p g := by
    refine ⟨by rw [Nat.mod_eq_of_lt hglt]; exact hg0, fun hsq => ?_⟩
    have hqr : IsQR p g := ⟨by rw [Nat.mod_eq_of_lt hglt]; exact hg0, hsq⟩
    have ht := (hTiff g hglt).mpr hqr
    rw [hg_nqrT] at ht; cases ht
  have hW_free : IsSqDiffFree p W := by
    unfold isSqFreeWitnessSym at hW
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
    rcases hW with ⟨⟨hWnd, hWlt⟩, hWdiff⟩
    refine ⟨⟨hWnd, hWlt⟩, fun a ha b hb hab hqr => ?_⟩
    have hba := hWdiff a ha b hb
    have hne : (a == b) = false := beq_false_of_ne hab
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hba
    have halt := hWlt a ha; have hblt := hWlt b hb
    have hqr_abs := (isQR_absDiff_iff hp hneg1 halt hblt hab).mp hqr
    have hdlt : (if b ≤ a then a - b else b - a) < p := by split <;> omega
    have ht := (hTiff _ hdlt).mpr hqr_abs
    rw [hba] at ht; cases ht
  refine ⟨⟨hW_free, hWlen⟩, fun A hA => ?_⟩
  by_cases hlen1 : A.length ≤ 1
  · omega
  · cases A with
    | nil => simp at hlen1
    | cons a0 rest =>
      cases rest with
      | nil => simp at hlen1
      | cons a1 rest' =>
        have ha0lt : a0 < p := hA.1.2 a0 (List.mem_cons_self ..)
        have ha1lt : a1 < p := hA.1.2 a1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne01 : a1 ≠ a0 := by
          have hnd := (List.nodup_cons.mp hA.1.1).1
          intro h; subst h; exact hnd (List.mem_cons_self ..)
        let A1 := (a0 :: a1 :: rest').map (fun x => (x + (p - a0)) % p)
        have hA1 : IsSqDiffFree p A1 := sqDiffFree_translate hp_pos hA
        have h0_mem : 0 ∈ A1 := List.mem_map.mpr ⟨a0, List.mem_cons_self .., by
          rw [Nat.add_sub_of_le (by omega), Nat.mod_self]⟩
        let d := (a1 + (p - a0)) % p
        have hd_mem : d ∈ A1 := List.mem_map.mpr ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
        have hd0 : d % p ≠ 0 := by
          rw [Nat.mod_mod]; intro h0
          by_cases hle : a0 ≤ a1
          · have : (a1 + (p - a0)) % p = a1 - a0 := by
              rw [show a1 + (p - a0) = (a1 - a0) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hd_ne0 : d ≠ 0 := by intro h; rw [h, Nat.zero_mod] at hd0; exact hd0 rfl
        have hd_qnr : IsQNR p d := by
          refine ⟨hd0, fun hsq => ?_⟩
          have hd_eq : (d + p - 0) % p = d := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
          exact hA1.2 d hd_mem 0 h0_mem hd_ne0 (by rw [hd_eq]; exact ⟨hd0, hsq⟩)
        obtain ⟨di, _, hdi_inv⟩ := prime_exists_inv hp hd0
        have hdi_qnr : IsQNR p di := inv_qnr_is_qnr hp hd_qnr hdi_inv
        let r := (g * di) % p
        have hr_qr : IsQR p r := qnr_mul_qnr_is_qr hp hodd hg_qnr hdi_qnr
        let A2 := A1.map (fun x => (r * x) % p)
        have hA2 : IsSqDiffFree p A2 := sqDiffFree_scale_qr hp hr_qr hA1
        have h0_A2 : 0 ∈ A2 := List.mem_map.mpr ⟨0, h0_mem, by simp⟩
        have hg_A2 : g ∈ A2 := List.mem_map.mpr ⟨d, hd_mem, by
          calc (r * d) % p = (((g * di) % p) * d) % p := rfl
            _ = (((g * di) % p) % p * (d % p)) % p := Nat.mul_mod _ _ p
            _ = ((g * di) % p * (d % p)) % p := by rw [Nat.mod_mod]
            _ = ((g * di) * d) % p := (Nat.mul_mod _ _ p).symm
            _ = (g * (d * di)) % p := by rw [Nat.mul_assoc, Nat.mul_comm di d]
            _ = (g % p * ((d * di) % p)) % p := Nat.mul_mod _ _ p
            _ = (g % p * 1) % p := by rw [hdi_inv]
            _ = g := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hglt]⟩
        let B := (A2.erase 0).erase g
        have hB_nd : B.Nodup := List.Nodup.erase g (List.Nodup.erase 0 hA2.1.1)
        have hB_sub : ∀ b ∈ B, b ∈ commonSym p g T := by
          intro b hb
          have hbg : b ≠ g := ne_of_mem_erase_nodup (List.Nodup.erase 0 hA2.1.1) hb
          have hb1 : b ∈ A2.erase 0 := List.mem_of_mem_erase hb
          have hb0 : b ≠ 0 := ne_of_mem_erase_nodup hA2.1.1 hb1
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase hb1
          have hblt : b < p := hA2.1.2 b hbA2
          have hb_nqr : ¬ IsQR p b := by
            have h1 := hA2.2 b hbA2 0 h0_A2 hb0
            have h2 : (b + p - 0) % p = b := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
            rwa [h2] at h1
          have hbg_nqr : ¬ IsQR p (if g ≤ b then b - g else g - b) := fun hq =>
            hA2.2 b hbA2 g hg_A2 hbg ((isQR_absDiff_iff hp hneg1 hblt hglt hbg).mpr hq)
          unfold commonSym; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hblt, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨⟨⟨hb0, hbg⟩, ?_⟩, ?_⟩
          · cases hq : qrGet10Fast T b
            · rfl
            · exact absurd ((hTiff b hblt).mp hq) hb_nqr
          · have hdlt : (if g ≤ b then b - g else g - b) < p := by split <;> omega
            cases hq : qrGet10Fast T (if g ≤ b then b - g else g - b)
            · rfl
            · exact absurd ((hTiff _ hdlt).mp hq) hbg_nqr
        have hB_adj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → qnrAdjSym10 T a b = true := by
          intro a ha b hb hab
          have haA2 : a ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase ha)
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
          have halt : a < p := hA2.1.2 a haA2
          have hblt : b < p := hA2.1.2 b hbA2
          unfold qnrAdjSym10; rw [Bool.not_eq_true']
          have hdlt : (if b ≤ a then a - b else b - a) < p := by split <;> omega
          cases hq : qrGet10Fast T (if b ≤ a then a - b else b - a)
          · rfl
          · exact absurd ((isQR_absDiff_iff hp hneg1 halt hblt hab).mpr ((hTiff _ hdlt).mp hq)) (hA2.2 a haA2 b hbA2 hab)
        have hB_len : B.length + 2 = (a0 :: a1 :: rest').length := by
          have hlen2 : A2.length = (a0 :: a1 :: rest').length := by simp [A2, A1]
          have hg_er : g ∈ A2.erase 0 := (List.mem_erase_of_ne hg0).mpr hg_A2
          have h1 : (A2.erase 0).length = A2.length - 1 := List.length_erase_of_mem h0_A2
          have h2 : B.length = (A2.erase 0).length - 1 := List.length_erase_of_mem hg_er
          have hpos : 2 ≤ A2.length := by rw [hlen2]; simp
          omega
        by_cases hgt : m - 1 ≤ B.length
        · exact False.elim (verifyColorRefute_sound (qnrAdjSym10_symm T) (m - 1) (commonSym p g T) B stream []
            hB_nd hB_sub hB_adj hgt href)
        · omega

end UncondCrowns.ExactExtremals
