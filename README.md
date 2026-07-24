# Uni-Speed Bridge: Layer-2 Bitcoin Batching Framework

## Overview
Uni-Speed Bridge is a high-performance, concurrent Layer-2 off-chain transaction batching framework designed for the Bitcoin network. It leverages **Merkle Trees** and **Polynomial Commitments** to achieve secure, scalable, and verifiable transaction processing, aiming for theoretical throughputs of up to 100,000 TPS.

## Key Features
* **Concurrent Hashing:** Utilizes Go's goroutines and channels for parallel transaction processing and state updates.
* **Write-Ahead Logging (WAL):** Ensures structural data integrity and fault tolerance before committing state changes.
* **Cryptographic Proofs:** Integrates Merkle root generation and Polynomial Commitments for lightweight batch verification.
* **Bitcoin Core Integration:** Designed to interact seamlessly with `bitcoind` via JSON-RPC.

## Repository Contents
* `unispeed_bridge.go`: The core Go implementation containing the batching logic, WAL, and hashing mechanisms.
* `UniSpeedBridge_ResearchPaper_noemail.pdf`: The complete academic research paper detailing the system architecture, complexity analysis, and architectural limitations.

## Author
N. Thirugnanamuthu
